import { fileURLToPath } from 'node:url'
import { createSections } from '@nyu-acsys/docs-kit/sections'

const root = fileURLToPath(new URL('../', import.meta.url))

export const tutorialChapters = [
  { path: 'tutorial/', label: '1', title: 'Getting started' },
  { path: 'tutorial/contracts', label: '2', title: 'Contracts and ownership' },
  { path: 'tutorial/higher-order', label: '3', title: 'Higher-order functions' },
  { path: 'tutorial/concurrent-proofs', label: '4', title: 'Concurrent proofs' },
  { path: 'tutorial/weak-memory', label: '5', title: 'Weak memory' },
  { path: 'tutorial/ocaml-subset', label: '6', title: 'OCaml coverage' },
  { path: 'tutorial/semantics', label: '7', title: 'Semantics and verification limits' }
]

export default {
  root,
  sections: createSections({ root, chapters: tutorialChapters }),
  pagesBase: '/caravan/',
  sourceExtensions: ['ml', 'mli', 'mlp'],
  exampleSources: ['examples'],
  grammars: [
    { file: new URL('../../vs-code/syntaxes/spec.tmLanguage.json', import.meta.url), aliases: ['caravan-spec'] },
    { file: new URL('../../vs-code/syntaxes/ocaml-injection.tmLanguage.json', import.meta.url), aliases: ['caravan-annotation'] },
    { file: new URL('../../vs-code/syntaxes/proof.tmLanguage.json', import.meta.url), aliases: ['proof', 'caravan-proof'] },
    { file: new URL('./caravan.tmLanguage.json', import.meta.url), aliases: ['caravan', 'caravan-ocaml'] }
  ]
}
