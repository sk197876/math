(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    Extend a bounded Lipschitz multiplier using Federer’s scalar
    extension and an interval truncation to retain both bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities ScalarLipschitzExtensionUP ScalarLipschitzExtensionConstruction
  CubicalRetraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoefficientLipschitzExtension.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Variables (U : set X) (a : X -> R).

Theorem gt_7_18_bounded_coefficient_extension (B Lambda : R) :
  0 <= B -> 0 <= Lambda ->
  (forall x, U x -> `|a x| <= B) ->
  (forall x y, U x -> U y -> `|a x-a y| <= Lambda*NX (x-y)) ->
  exists b : X -> R, (forall x, U x -> b x = a x) /\ (forall x, `|b x| <= B) /\
    forall x y, `|b x-b y| <= Lambda*NX (x-y).
Proof.
move=> hB hL hA hLip.
have hZero : (forall x, U x -> a x = 0) ->
    exists b : X -> R, (forall x, U x -> b x = a x) /\ (forall x, `|b x| <= B) /\
      forall x y, `|b x-b y| <= Lambda*NX (x-y).
  move=> hz; exists (fun _ => 0); split; first by move=> x hx; rewrite hz.
  by split; [move=> x; rewrite normr0 | move=> x y; rewrite subrr normr0 mulr_ge0 ?inner_norm_nonnegative].
case: (eqVneq B 0)=> [eB|hBn].
  apply: hZero=> x hx.
  have h := hA x hx.
  by apply/eqP; rewrite -normr_le0 -eB.
case: (pselect (exists x, U x))=> hU; last by apply: hZero=> x hx; exfalso; apply: hU; exists x.
have hBp : 0 < B by rewrite lt_neqAle eq_sym hBn hB.
pose d x y := Lambda*NX (x-y).
have hD : @is_pseudometric_on_set R X setT d.
  split; first by move=> x y _ _; rewrite /d mulr_ge0 ?inner_norm_nonnegative.
  split; first by move=> x _; rewrite /d subrr inner_norm0 mulr0.
  split.
  - by move=> x y _ _; rewrite /d -opprB inner_normN.
  move=> x y z _ _ _.
  have e : x-z = (x-y)+(y-z) by rewrite addrA subrK.
  have h := ler_wpM2l hL (inner_norm_triangle hX (x-y) (y-z)).
  by rewrite /d e -mulrDr.
have [v [hv hvL]] := @scalar_lipschitz_extension_exists R X setT U d a hD
  (fun _ _ => Logic.I) hU hLip.
pose b x := B*cubical_clamp (B^-1*v x).
exists b; split.
- move=> x hx.
  have h1 : `|B^-1*v x| <= 1.
    rewrite hv // normrM normfV.
    apply: le_trans (ler_wpM2l _ (hA x hx)) _; first by rewrite invr_ge0 normr_ge0.
    by rewrite (ger0_norm hB) mulVf ?gt_eqF.
  rewrite /b cubical_clamp_id; last by move: h1; rewrite ler_norml.
  by rewrite mulrA mulfV ?gt_eqF // mul1r hv.
split.
- move=> x; rewrite /b normrM (ger0_norm hB).
  by move: (ler_wpM2l hB (cubical_clamp_bound (B^-1*v x))); rewrite mulr1.
move=> x y.
rewrite /b -mulrBr normrM (ger0_norm hB).
apply: le_trans (ler_wpM2l hB (cubical_clamp_lipschitz (B^-1*v x) (B^-1*v y))) _.
rewrite -mulrBr normrM normfV (ger0_norm hB) mulrA mulfV ?gt_eqF ?mul1r //.
exact: (hvL x y Logic.I Logic.I).
Qed.
End CoefficientLipschitzExtension.
