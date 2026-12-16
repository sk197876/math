(** OpenAI (2026), Proposition 7.3. Comparison with a zero of a smooth map *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct NormDifferentialLinear NormRegularityOperations.

From Federer Require Import LinearBasis NormClassOneUP NormFiniteLinearBound
  ContinuousOperatorNorm NormOperatorNorm NormClassOneLocalLipschitz.
From Federer Require Import ProductInnerDifferential NormDifferentialLocal
  NormDifferentialArithmetic NormDifferentialDirectional.
From OpenAI2026aer Require Import GluedOperator.
From OpenAI2026aer Require Import OperatorCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedSubstitution.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variables (d : nat) (e : 'I_d -> X) (basis : is_basis e).
Local Notation H := (Hom X Y).
Variables (Z : lmodType R) (NZ : Z -> R) (gz : is_real_norm NZ).
Variables (m : nat) (b : 'I_m -> Z) (hb : is_basis b).
Variables (A : set Z) (g : Z -> X) (F : X -> Y).
Local Notation ON := (@aer_glued_operator_norm R X Y NX NY gx gy d e basis).
Local Notation op := (@aer_glued_operator_laws R X Y NX NY gx gy d e basis).
Local Notation GN := (@aer_glued_operator_norm R Z X NZ NX gz gx m b hb).
Local Notation gp := (@aer_glued_operator_laws R Z X NZ NX gz gx m b hb).
Local Notation GH := (@aer_glued_operator_metric R Z X NZ NX gz gx m b hb).


(** Source for [aer_glued_difference]: blueprint ce:center,
    eq:ce:geometry. Subtract the differential on the comparison
    field before estimating the two terms. *)
Lemma aer_glued_difference (L M : H) (C K h u : R) (v w : X) :
  0 <= C -> 0 <= K -> 0 <= h -> 0 <= u ->
  ON (L-M) <= C*h -> ON M <= C ->
  NX v <= K*u -> NX (v-w) <= h*u -> M w = 0 ->
  NY (L v) <= C*(K+1)*h*u.
Proof.
move=> cp kp hp up gap small lv vw zero.
have nd := norm_operator_nonnegative (op (L-M)).
have nm := norm_operator_nonnegative (op M).
have one := le_trans (norm_operator_bound (op (L-M)) v)
  (ler_pM nd (real_seminorm_nonnegative gx.1 _) gap lv).
have two := le_trans (norm_operator_bound (op M) (v-w))
  (ler_pM nm (real_seminorm_nonnegative gx.1 _) small vw).
have tri := real_seminorm_triangle gy.1 ((L-M) v) (M (v-w)).
have eqn : (L-M) v+M (v-w) = L v.
  by rewrite (linB (hom_linear M)) (linB (hom_eval_linear _)) zero subr0 subrK.
rewrite eqn in tri.
apply: le_trans (le_trans tri (lerD one two)) _.
have eqn0 : C*h*(K*u)+C*(h*u) = C*(K+1)*h*u by ring.
by rewrite eqn0.
Qed.

(** Source for [aer_glued_substitution]: blueprint ce:center,
    eq:ce:geometry. The comparison field may vary with the point.
    We use its value and differential there, and the vanishing
    of the composite on a neighbourhood. *)
Theorem aer_glued_substitution :
  A 0 -> norm_class gz gx A g 1%N -> norm_class gx gy setT F 2%N ->
  exists (D : Z -> Hom Z Y) (C r : R),
    [ /\ 0 < C, 0 < r,
      (forall z, A z -> has_norm_differential NZ NY A (fun x => F (g x)) z (D z)) &
      forall z h, A z -> NZ z < r -> 0 <= h < r ->
        forall B f (L M : Hom Z X), B z ->
        has_norm_differential NZ NX A g z L ->
        has_norm_differential NZ NX B f z M ->
        (forall x, B x -> F (f x) = 0) ->
        NX (g z-f z) <= h -> (forall v, NX (L v-M v) <= h*NZ v) ->
        NY (F (g z)) <= C*h /\ forall v, NY (D z v) <= C*h*NZ v ].
Proof.
move=> origin cg cf.
have [J [C [s [cp sp df small lip]]]] := @aer_glued_operator_control R X Y NX NY
  gx gy d e basis F (g 0) cf.
have [P [cont dg]] := @aer_derivative_field R Z X NZ NX gz gx GN GH gp A g 0 cg.
have [u [up close]] := (norm_class_continuous cg origin).2 _ (divr_gt0 sp (ltr0n R 2)).
have [t [tp near]] := (norm_class_continuous cont origin).2 _ ltr01.
pose K := 1+GN (P 0).
have kp : 0 < K by have := norm_operator_nonnegative (gp (P 0)); rewrite /K; lra.
have one : 1 <= K by rewrite /K lerDl (norm_operator_nonnegative (gp _)).
have large : C <= C*(K+1) by rewrite -[leLHS]mulr1; apply: ler_wpM2l; lra.
exists (fun z => hom_comp (J (g z)) (P z)), (C*(K+1)), (Num.min u (Num.min t (s/2))).
split.
- exact (lt_le_trans cp large).
- by rewrite !lt_min up tp divr_gt0.
- move=> z az; exact (@norm_differential_compose_on R Z X Y NZ NX NY gz gx gy
    A setT g F z (P z) (J (g z)) (fun _ _ => I) (dg _ az) (df _)).
move=> z h az; rewrite !lt_min=> /andP[zu /andP[zt _]] /andP[hp low].
have hs : h < s/2 by move: low=> /andP[_ /andP[_ hh]].
move=> B f L M bz dl dm nil gap close0.
have z0 : A (0+z) by rewrite add0r.
have left := close _ z0 zu; rewrite add0r in left.
have bound := near _ z0 zt; rewrite add0r in bound.
have tri := real_seminorm_triangle gx.1 (g z-g 0) (f z-g z).
rewrite addrC addrA subrK (real_seminorm_subtract gx.1 (f z) (g z)) in tri.
have left0 : NX (g z-g 0) < s by lra.
have right : NX (f z-g 0) < s by lra.
have [low0 low1] := lip _ _ left0 right.
have bd := ler_wpM2l (ltW cp) gap.
split.
- rewrite (nil _ bz) subr0 in low0.
  exact (le_trans (le_trans low0 bd) (ler_wpM2r hp large)).
have same : P z = L := norm_differential_unique gz gx (dg _ az) dl.
have test := @norm_differential_compose_on R Z X Y NZ NX NY gz gx gy B setT f F z M
  (J (f z)) (fun _ _ => I) dm (df _).
have zero := norm_differential_unique gz gy
  (norm_differential_domain_agreement gz nil test)
  (norm_differential_constant gz gy 0 (norm_differential_interior dm)).
have lk : GN L <= K.
  rewrite -same /K.
  have hi := real_seminorm_triangle GH.1 (P z-P 0) (P 0).
  by rewrite subrK in hi; exact (le_trans hi (lerD (ltW bound) (lexx _))).
move=> v; rewrite hom_compE same.
have vz := real_seminorm_nonnegative gz.1 v.
apply: (aer_glued_difference (ltW cp) (ltW kp) hp vz (le_trans low1 bd)
  (small _ right) (le_trans (norm_operator_bound (gp L) v) (ler_wpM2r vz lk))
  (close0 v)).
by rewrite -hom_compE zero hom_zeroE.
Qed.
End GluedSubstitution.
