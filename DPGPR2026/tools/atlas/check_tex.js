// Render every math snippet of the explanations with KaTeX; report the failures.
// Usage: node check_tex.js [SNIPPETS.json], by default tex-snippets.json of this folder.
const path = require('path');
const katex = require(path.join(__dirname, '..', '..', 'atlas', 'vendor', 'katex', 'katex.min.js'));
global.window = {}; require(path.join(__dirname, '..', '..', 'atlas', 'macros.js'));
const snippets = require(process.argv[2] ? path.resolve(process.argv[2]) : './tex-snippets.json');
let bad = 0;
for (const t of snippets) {
  try { katex.renderToString(t, { macros: Object.assign({}, window.ATLAS_MACROS), throwOnError: true, strict: 'ignore' }); }
  catch (e) { bad++; console.log('FAIL:', t.slice(0, 160), '\n   ', String(e.message).slice(0, 160)); }
}
console.log(snippets.length + ' snippets, ' + bad + ' failures');
