import { mkdirSync, readFileSync, readdirSync, writeFileSync, rmSync, renameSync } from 'node:fs';
import { join, dirname, basename } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = dirname(fileURLToPath(import.meta.url));
const web = join(root, 'web');
const lean = dirname(root);
const docs = join(root, '..', '..', '..', 'docs');
const read = path => readFileSync(path, 'utf8');
const escape = text => text.replace(/&/g, '&amp;').replace(/</g, '&lt;')
  .replace(/>/g, '&gt;').replace(/"/g, '&quot;');
const fullName = 'Kontorovich.ApollonianLocalGlobal.';
const declarations = [...new Set(read(join(root, 'lean_decls')).trim().split(/\s+/))];
const sources = new Map(readdirSync(lean).filter(file => file.endsWith('.lean'))
  .map(file => [file, read(join(lean, file)).split('\n')]));
const definitions = new Map();
for (const name of declarations) {
  if (!name.startsWith(fullName)) throw new Error('Unsupported declaration: ' + name);
  const localName = name.slice(fullName.length);
  const hits = [];
  for (const [file, lines] of sources) {
    for (const [line, text] of lines.entries()) {
      const match = /^(?:(?:noncomputable|protected|private|public) )*(?:theorem|lemma|def|structure|abbrev|inductive|class) ([\w'.]+)/.exec(text);
      if (match && (localName === match[1] || localName.endsWith('.' + match[1]))) {
        hits.push({ file, line: line + 1, exact: localName === match[1] });
      }
    }
  }
  const exact = hits.filter(hit => hit.exact);
  const candidates = exact.length ? exact : hits;
  if (candidates.length !== 1) throw new Error(name + ' matches ' + JSON.stringify(candidates));
  definitions.set(name, candidates[0]);
}


const extraFiles = new Map();
function sourceFile(file) {
  const name = basename(file);
  const id = 'file-' + name;
  extraFiles.set(id, {name, path:join(lean, file)});
  return '#' + id;
}
const chapterNames = ['orbit','windows','congruence','major','minor','spectral','shells','conclusion'];
let statements = 0, proofs = 0;
function chapterBody(name) {
  const html = read(join(web,name+'.html'));
  const body = html.match(/<div class="main-text">([\s\S]*?)<\/div>\s*<!--main-text -->/)[1];
  return body.replace(/<div class="thm_header_extras">[\s\S]*?(?=<div class="\w+_thmcontent">)/g, block => {
    const names = [...block.matchAll(/href\s*=\s*"(?:[^"]*\/find\/#doc\/|sources\.html#)([^"]+)"/g)].map(m=>m[1]);
    if (!names.length) throw Error('Missing Lean declarations in '+name);
    const links = names.map(n=>'<a href="#'+n+'">'+escape(n.slice(fullName.length))+'</a>').join(' ');
    return '</h3><details class="lean-links"><summary>Lean</summary>'+links+'</details>';
  }).replace(/<div class="\w+_thmheading">\s*<span class="\w+_thmcaption">\s*(\w+)\s*<\/span>\s*<span class="\w+_thmlabel">([^<]+)<\/span>\s*<span class="\w+_thmtitle">([^<]+)<\/span>/g,
      (_,kind,no,title)=>{statements++;return '<h3>'+kind+' '+no+' · '+title;})
    .replace(/<div class="proof_wrapper" id="([^"]+)">[\s\S]*?<div class="proof_content">([\s\S]*?)\n  <\/div>\s*<\/div>/g,
      (_,id,content)=>{proofs++;return '<details id="'+id+'"><summary>Proof</summary>'+content+'</details>';})
    .replace(/href\s*=\s*"(?:chap-[\w-]+|sect0001)\.html#/g,'href="#')
    .replace('href ="../../../Vendored/OAI/Uniform.lean"','href="'+(name==='chap-minor'?sourceFile('../Vendored/OAI/Uniform.lean'):'')+'"');
}
const chapters = chapterNames.map(name=>{
  let body = chapterBody('chap-'+name);
  const heading = body.match(/<h1 id="([^"]+)">([^<]+)<\/h1>/);
  body = body.replace(heading[0],'');
  if (name==='shells') body += chapterBody('sect0001').replace(/<h1 (.*?)>(.*?)<\/h1>/,'<h2 $1>$2</h2>');
  return '<details class="chapter" id="'+heading[1]+'"><summary>'+heading[2]+'</summary>'
    + '<div class="chapter-body">'+body+'<a class="return" href="#chapters">All chapters</a></div></details>';
}).join('\n');
if (statements !== 127 || proofs !== 124 || /thm_header|proof_wrapper|modal-container|✓/.test(chapters))
  throw Error('Incomplete chapter conversion: '+statements+' statements, '+proofs+' proofs');

const sheet = read(join(lean, 'math_deviations.md'));
// Render Markdown inline formulas in the summary and comparison notes.
const prose = text => escape(text).replace(/\$([^$\n]+)\$/g, (_,tex) => '\\(' + tex + '\\)');
const summaryRows = [];
const changes = sheet.split(/^## /m).slice(1).map((block, i) => {
  const [heading,...entries] = block.trim().split(/^### /m);
  const id = 'section-' + (i+1);
  const title = escape(heading.trim());
  const items = entries.map((entry,j) => {
    const [label,...body] = entry.trim().split('\n\n');
    const correction = body[0] === '<!-- correction -->';
    const clarification = body[0] === '<!-- clarification -->';
    if (correction || clarification) {
      body.shift();
      summaryRows.push({label:label.split(' · PDF')[0], id:id+'-'+(j+1)});
    }
    const links = body.pop()?.split(' · ') ?? [];
    if (body.length < 2 || !label || !links.length) throw new Error('Incomplete note: '+label);
    const paragraphs = body.map(p => '<p>'+prose(p)+'</p>').join('');
    const evidence = '<footer>'+links.map(link => {
      const match = link.match(/^\[([^\]]+)\]\(([^)]+)\)$/);
      if (!match) throw new Error('Invalid source reference: '+link);
      const path = match[2].startsWith('../../docs/index.html#') ? match[2].slice('../../docs/index.html'.length) : sourceFile(match[2]);
      return '<a class="evidence" href="'+escape(path)+'">'+escape(match[1])+'</a>';
    }).join(' · ')+'</footer>';
    return '<article id="'+id+'-'+(j+1)+'" class="'+(correction?'correction':'comparison')+'">'
      + '<h3>'+escape(label)+'</h3>'
      + paragraphs + evidence + '</article>';
  });
  return '<details id="'+id+'"><summary>'+title+'</summary>'+items.join('')+'</details>';
}).join('');
const [intro,list] = sheet.split('**Corrections and clarification**')[1].trim().split('\n\n');
const points = list.split('\n');
if (points.length !== summaryRows.length) throw Error('Review summary is out of sync');
const summary = '<p>'+escape(intro)+'</p><ul>'+points.map((point,i)=>{
  const {label,id} = summaryRows[i];
  const prefix = '- **'+label+'**. ';
  if (!point.startsWith(prefix)) throw Error('Mismatched reference: '+label);
  return '<li><a href="#'+id+'">'+escape(label)+'</a>. '+prose(point.slice(prefix.length))+'</li>';
}).join('')+'</ul>';
const [,citation,overview] = sheet.split('\n\n');
const cite = escape(citation).replace(/\[([^\]]+)\]\((https:\/\/doi.org\/[^)]+)\)/,'<a href="$2">$1</a>')
  .replace(/\*([^*]+)\*/g,'<em>$1</em>');
const lead = prose(overview) + ' Typographical changes are noted in the text.';
let sourceHtml = '';
for (const [name, {file, line}] of definitions) {
  // A fixed number of lines can omit the conclusion of a long theorem.
  const lines = sources.get(file);
  const excerpt = [];
  for (let i = line - 1; i < lines.length; ++i) {
    if (i >= line && /^\S/.test(lines[i]) && !/^(?:\||:=|where\b)/.test(lines[i])) break;
    excerpt.push(lines[i]);
  }
  while (excerpt.length && !excerpt.at(-1).trim()) excerpt.pop();
  const proof = excerpt.findIndex(t => /:=\s*by\s*(?:--.*)?$/.test(t));
  const split = proof >= 0 && excerpt.length > proof + 6 ? proof + 1 : excerpt.length;
  const code = (start, end) => '<pre>' + excerpt.slice(start,end).map((text, i) =>
    '<span class="line"><span aria-hidden="true">' + (line + start + i) +
    '</span>' + escape(text) + '</span>').join('\n') + '</pre>';
  const notes = ['vector_orbit_card', 'paired_support_three', 'determinant_normalization',
    'spin_annulus_counts', 'WordShell.energy_of_ranges', 'WordShell.medium_range',
    'WordShell.large_range', 'WordShell.large_budget', 'shell_estimate_at', 'shell_family_of_word_counts',
    'theorem_7_3', 'theorem_8_5', 'theorem_9_5', 'lemma_5_1', 'lemma_5_2', 'theorem_6_1', 'theorem_6_2',
    'shell_scale_selection', 'shell_family_of_regular_counts', 'analytic_estimate_at', 'exception_count_effective',
    'minor_equal_bend_bound', 'PrimitiveIntegralPacking.theorem_1_2_effective'];
  let note = '';
  if (notes.includes(name.slice(fullName.length))) {
    const before = lines.slice(0, line - 1).join('\n').trimEnd();
    const start = before.lastIndexOf('/--');
    if (start >= 0 && before.endsWith('-/')) note = '<p>' +
      escape(before.slice(start + 3, -2).trim()).replace(/\n\n/g, '</p><p>') + '</p>';
  }
  sourceHtml += '<template id="'+name+'"><h2>'+escape(name.slice(fullName.length))
    +'</h2>'+note+code(0,split)
    +(split<excerpt.length?'<details><summary>Proof</summary>'+code(split,excerpt.length)+'</details>':'')+'</template>';
}
for (const [id,{name,path}] of extraFiles) {
  sourceHtml += '<template id="'+id+'"><h2>'+name+'</h2><pre>'
    +escape(read(path))+'</pre></template>';
}
const sections = {LICENSE:read(join(web,'mathjax','LICENSE')).replaceAll('--','- -'), CSS:read(join(root,'site.css')), SVG:read(join(root,'unit-gasket.svg')),
  SUMMARY:summary, CHAPTERS:chapters, CHANGES:'<p>'+cite+'</p><p>'+lead+'</p>'+changes, SOURCES:sourceHtml,
  MATH:read(join(web,'mathjax','tex-svg.js')).replace(/<\/script/gi,'<\\/script')};
const page = read(join(root,'src','reader.html.in')).replace(/@@([A-Z]+)@@/g,(_,key)=>sections[key]);
const markup = page.replace(/<script>[\s\S]*?<\/script>/g,'');
const ids = new Set();
for (const [,id] of markup.matchAll(/\sid="([^"]+)"/g)) {
  if (ids.has(id)) throw Error('Duplicate id: '+id);
  ids.add(id);
}
for (const [,url] of markup.matchAll(/\s(?:src|href)\s*=\s*"([^"]+)"/g)) {
  if (/^https:\/\//.test(url)) continue;
  if (!url.startsWith('#') || !ids.has(url.slice(1))) throw Error('Unresolved link: '+url);
}
mkdirSync(docs, { recursive:true });
writeFileSync(join(docs,'index.html.tmp'),page);
renameSync(join(docs,'index.html.tmp'),join(docs,'index.html'));
// plasTeX emits chapter pages as intermediates. Ship only the assembled reader.
for (const name of [...chapterNames.map(n=>'chap-'+n), 'sect0001', 'index', 'dep_graph_document',
    'changes', 'sources', 'sect0002', 'sect0003', 'sect0004', 'chap-external']) {
  rmSync(join(web,name+'.html'),{force:true});
}
rmSync(join(root,'src','web.paux'),{force:true});
console.log('Verified '+statements+' statements, '+proofs+' proofs and '+definitions.size+' declarations.');
