#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
"""On which axioms does anything in the five packages depend?

Run in asm/ after `lake build` in all of them:  python3 testing/audit.py
It writes .lake/Audit.lean, which imports every module and follows all that each of its constants uses, each constant once: ten seconds.
Expected are propext, Classical.choice and Quot.sound, and nothing else."""
import glob, os, subprocess, sys
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
mods = sorted(os.path.basename(f)[:-5] for d in ['..', '../kat', '../opt', '../clight', '.'] for f in glob.glob(f'{here}/{d}/*.lean'))
text = 'import Lean\n' + ''.join(f'import {m}\n' for m in mods) + '''
open Lean
def ours : List Name := [''' + ', '.join('`' + m for m in mods) + ''']
/-- everything that the constants on the stack use, each looked at once -/
partial def walk (env : Environment) (seen : Std.HashSet Name) (ax : List Name) : List Name → Std.HashSet Name × List Name
  | [] => (seen, ax)
  | c :: st =>
    if seen.contains c then walk env seen ax st else
    let seen := seen.insert c
    match env.find? c with
    | none => walk env seen (c :: ax) st
    | some i =>
      let ax := match i with | .axiomInfo _ => c :: ax | _ => ax
      let us := i.type.getUsedConstants ++ (match i with | .thmInfo v => v.value.getUsedConstants | .defnInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants | .inductInfo v => v.ctors.toArray | _ => #[])
      walk env seen ax (us.foldl (init := st) fun st u => if seen.contains u then st else u :: st)
run_cmd do
  let env ← getEnv
  let mut all : List Name := []
  let mut n : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if ours.contains m then
      n := n + d.constNames.size
      all := d.constNames.toList ++ all
  let (seen, ax) := walk env {} [] all
  logInfo m!"{n} constants in {ours.length} modules, {seen.size} with all that they use; axioms: {ax}"
'''
out = os.path.join(here, '.lake', 'Audit.lean')
open(out, 'w').write(text)
r = subprocess.run(['lake', 'env', 'lean', out], cwd=here, capture_output=True, text=True)
said = [l for l in (r.stdout + r.stderr).splitlines() if 'libleanshared' not in l]
print('\n'.join(said))
found = [l.split('axioms: [')[1].rstrip(']').split(', ') for l in said if 'axioms: [' in l]
sys.exit(0 if r.returncode == 0 and found and set(found[0]) <= {'propext', 'Classical.choice', 'Quot.sound'} else 1)
