From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals topology constructive_ereal.
From Kolasinski2026 Require Import HsysTheorem47.
From Ltac2 Require Import Ltac2 Constr Printf.
Import Constr.Unsafe.

Ltac2 print_path (tag : string) (r : Std.reference) :=
  let p := Env.path r in
  let s := String.concat "." (List.map Ident.to_string p) in
  printf "%s %s" tag s.

Ltac2 is_project (r : Std.reference) : bool :=
  match Env.path r with
  | h :: _ => let s := Ident.to_string h in
     List.exist (fun t => String.equal s t) ["Federer"; "Allard"; "DPDRG"; "DPGPR"; "GT2001"; "Giusti2003"; "Hajlasz2000"; "Giaquinta1998"; "Kolasinski2026"]
  | [] => false
  end.

Ltac2 rec walk (f : Std.reference -> constr -> unit) (c : constr) : unit :=
  match kind c with
  | Rel _ => () | Var _ => () | Meta _ => () | Evar _ args => Array.iter (walk f) args
  | Sort _ => ()
  | Cast c _ t => walk f c; walk f t
  | Prod b c => walk f (Binder.type b); walk f c
  | Lambda b c => walk f (Binder.type b); walk f c
  | LetIn b v c => walk f (Binder.type b); walk f v; walk f c
  | App g args => walk f g; Array.iter (walk f) args
  | Constant k _ => f (Std.ConstRef k) c
  | Ind i _ => f (Std.IndRef i) c
  | Constructor k _ => f (Std.ConstructRef k) c
  | Case _ p _ s brs => (let (p, _) := p in walk f p); walk f s; Array.iter (walk f) brs
  | Fix _ _ bs cs => Array.iter (fun b => walk f (Binder.type b)) bs; Array.iter (walk f) cs
  | CoFix _ bs cs => Array.iter (fun b => walk f (Binder.type b)) bs; Array.iter (walk f) cs
  | Proj _ _ c => walk f c
  | Uint63 _ => () | Float _ => () | String _ => ()
  | Array _ cs d t => Array.iter (walk f) cs; walk f d; walk f t
  end.

Ltac2 body_of (k : constant) (c : constr) : constr option :=
  let fl := { Std.rStrength := Std.Norm; Std.rBeta := false; Std.rMatch := false; Std.rFix := false;
    Std.rCofix := false; Std.rZeta := false; Std.rDelta := false; Std.rConst := [Std.ConstRef k] } in
  let c' := Std.eval_lazy fl c in
  if Constr.equal c c' then None else Some c'.

Ltac2 rec visit (seen_c : (constant, unit) FMap.t ref) (seen_i : (inductive, unit) FMap.t ref) (r : Std.reference) (c : constr) : unit :=
  match r with
  | Std.ConstRef k =>
    if FMap.mem k (seen_c.(contents)) then () else (
      seen_c.(contents) := FMap.add k () (seen_c.(contents));
      if is_project r then (
        walk (visit seen_c seen_i) (Constr.type c);
        match body_of k c with
        | Some b => print_path "T" r; walk (visit seen_c seen_i) b
        | None => print_path "O" r
        end)
      else print_path "X" r)
  | Std.IndRef i =>
    if FMap.mem i (seen_i.(contents)) then () else (
      seen_i.(contents) := FMap.add i () (seen_i.(contents));
      if is_project r then (
        print_path "I" r;
        walk (visit seen_c seen_i) (Constr.type c);
        let d := Ind.data i in
        let n := Ind.nconstructors d in
        let u := match kind c with Ind _ u => u | _ => Control.throw Not_found end in
        let rec go j := if Int.equal j n then () else (
          let k := Ind.get_constructor d j in
          walk (visit seen_c seen_i) (Constr.type (make (Constructor k u))); go (Int.add j 1)) in
        go 0)
      else print_path "X" r)
  | Std.ConstructRef k =>
    let u := match kind c with Constructor _ u => u | _ => Control.throw Not_found end in
    let i := Constructor.inductive k in
    visit seen_c seen_i (Std.IndRef i) (make (Ind i u))
  | Std.VarRef _ => ()
  end.

Goal True.
let seen_c := { contents := FMap.empty FSet.Tags.constant_tag } in
let seen_i := { contents := FMap.empty FSet.Tags.inductive_tag } in
let t := Constr.type constr:(@hsys_theorem_4_7) in walk (visit seen_c seen_i) t.
Abort.
