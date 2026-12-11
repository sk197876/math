// Render every math snippet of the explanations with KaTeX; report the failures.
const path = require('path');
const katex = require(path.join(__dirname, '..', '..', 'atlas', 'vendor', 'katex', 'katex.min.js'));
global.window = {}; require(path.join(__dirname, '..', '..', 'atlas', 'macros.js'));
const snippets = require('./tex-snippets.json');
let bad = 0;
for (const t of snippets) {
  try { katex.renderToString(t, { macros: Object.assign({}, window.ATLAS_MACROS), throwOnError: true, strict: 'ignore' }); }
  catch (e) { bad++; console.log('FAIL:', t.slice(0, 160), '\n   ', String(e.message).slice(0, 160)); }
}
console.log(snippets.length + ' snippets, ' + bad + ' failures');
