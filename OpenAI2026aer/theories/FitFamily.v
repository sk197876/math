(** OpenAI (2026), Lemma 7.1. The simultaneous choice and first failure of the dyadic fits *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitFamily.
Variables (R : realType) (m l : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation N := (inner_norm hA).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation fn := (E -> Y).
Local Notation domain := (nat -> X -> fn -> Prop).
Local Notation family := (nat -> X -> fn).
Variables (s : R) (valid accept : domain).
Local Notation radius := (aer_scale_radius 2 s).


(** Source for [aer_fit_scales]: blueprint ce:fit.
    Stop after the first failed test. The failed graph itself
    satisfies the estimates for a constructed fit. *)
Definition aer_fit_scales (F : family) :=
  forall x, N x <= s -> forall d,
    (forall b, (b < d)%N -> accept b x (F b x)) ->
    valid d x (F d x).

(** Source for [aer_fit_choice]: blueprint ce:fit,
    eq:ce:accept and the dyadic induction. No measurability of
    the choices in the horizontal centre is used. *)
Theorem aer_fit_choice :
  (forall x, N x <= s -> exists f, valid 0%N x f) ->
  (forall d x f, N x <= s -> valid d x f -> accept d x f ->
    exists g, valid d.+1 x g) ->
  exists F, aer_fit_scales F.
Proof.
move=> initial advance.
have first x : exists f, N x <= s -> valid 0%N x f.
  case: (leP (N x) s)=> low; last first.
    by exists (fun _ => 0).
  by have [f ok] := initial x low; exists f.
have step (z : nat * X * fn) : exists g,
    let d := z.1.1 in let x := z.1.2 in let f := z.2 in
    N x <= s -> valid d x f -> accept d x f -> valid d.+1 x g.
  case: z=> [[d x] f] /=.
  case: (pselect (N x <= s /\ valid d x f /\ accept d x f))=> [[low [ok yes]]|out].
  - by have [g next] := advance _ _ _ low ok yes; exists g.
  by exists (fun _ => 0)=> low ok yes; exfalso; apply: out.
have [base good] := choice first.
have [next use] := choice step.
pose F := fix F (d : nat) (x : X) : fn :=
  if d is b.+1 then next (b,x,F b x) else base x.
exists F=> x low d; elim: d=> [|d ih] earlier.
- exact (good x low).
have old b (small : (b < d)%N) := earlier b (ltn_trans small (ltnSn _)).
exact (use (d,x,F d x) low (ih old) (earlier _ (ltnSn d))).
Qed.

Variable F : family.

(** Source for [aer_fit_failures]: blueprint ce:center,
    eq:ce:tent. A centre with no failed test contributes no
    ball to the family. *)
Definition aer_fit_failures : set (X * R) :=
  [set z | N z.1 <= s /\ exists d, [ /\ z.2 = radius d,
    (forall b, (b < d)%N -> accept b z.1 (F b z.1)) &
    ~ accept d z.1 (F d z.1) ] ].

Local Notation fail := aer_fit_failures.
Hypothesis sp : 0 < s.

(** Source for [aer_fit_radius]: blueprint ce:fit. Every radius
    lies between zero and the initial scale. *)
Lemma aer_fit_radius d : 0 < radius d <= s.
Proof.
have pos : 0 < (2:R) by rewrite ltr0n.
have one : 1 <= (2:R)^+d by rewrite exprn_ege1 // ler1n.
rewrite /aer_scale_radius divr_gt0 ?exprn_gt0 //=.
by rewrite ler_pdivrMr ?exprn_gt0 // -{1}(mulr1 s); exact (ler_wpM2l (ltW sp) one).
Qed.

(** Source for [aer_fit_radius_order]: blueprint ce:fit. *)
Lemma aer_fit_radius_order d b : (b <= d)%N -> radius d <= radius b.
Proof.
move=> le.
elim: d le=> [|d ih] le.
- by move: le; rewrite leqn0=> /eqP ->.
case: (eqVneq b d.+1)=> [->|ne] //.
move: le; rewrite leq_eqVlt (negbTE ne)=> le.
have old := ih le.
have rp := (andP (aer_fit_radius d)).1.
rewrite aer_scale_radius_step; lra.
Qed.

(** Source for [aer_fit_failure_room]: blueprint ce:center,
    eq:ce:initialdefect and eq:ce:charge. The failed balls are
    contained in the chosen base ball. *)
Lemma aer_fit_failure_room r :
  2*s <= r -> forall y ell, fail (y,ell) -> N y+ell <= r.
Proof.
move=> room y ell [low [d [eqn _ _]]].
change (ell = radius d) in eqn.
rewrite eqn; apply: le_trans _ room; rewrite mulr_natl mulr2n.
exact (lerD low (andP (aer_fit_radius d)).2).
Qed.

(** Source for [aer_fit_active]: blueprint ce:center.
    A half-radius margin on the tent implies success through
    the whole scale in question. *)
Lemma aer_fit_active x d :
  N x <= s -> aer_tent fail x <= radius d/2 ->
  forall b, (b <= d)%N -> accept b x (F b x).
Proof.
move=> low short b bd.
have bound y ell (fy : fail (y,ell)) : ell <= s.
  have [_ [w [eqn _ _]]] := fy; change (ell = radius w) in eqn.
  by rewrite eqn; exact (andP (aer_fit_radius w)).2.
elim/ltn_ind: b bd=> b ih bd.
apply: contrapT=> out.
have fx : fail (x,radius b).
  split=> //; exists b; split=> // a ab.
  exact (ih _ ab (leq_trans (ltnW ab) bd)).
have near := (aer_tent_bounds (ltW sp) bound x).2 _ _ fx.
rewrite subrr inner_norm0 subr0 in near.
have pre := le_trans (aer_fit_radius_order bd) (le_trans near short).
have rp := (andP (aer_fit_radius d)).1.
by lra.
Qed.
End FitFamily.
