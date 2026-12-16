(** OpenAI (2026), Proposition 7.3. Local Lipschitz bounds for the mean curvature as a function of the jet *)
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
From OpenAI2026aer Require Import OperatorCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedOperator.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variables (d : nat) (e : 'I_d -> X) (basis : is_basis e).
Local Notation H := (Hom X Y).


(** Source for [aer_glued_operator_norm]: blueprint ce:center,
    eq:ce:geometry. Equip linear maps from a finite dimensional
    space with the operator norm. *)
Definition aer_glued_operator_norm (F : H) : R :=
  norm_operator_norm gx gy (@norm_finite_linear_bounded R X Y NX NY
    gx gy d e basis F).

Local Notation ON := aer_glued_operator_norm.

(** Source for [aer_glued_operator_laws]: blueprint ce:center,
    eq:ce:geometry. Use the least homogeneous bound. *)
Lemma aer_glued_operator_laws F : is_norm_operator_norm NX NY F (ON F).
Proof. exact: norm_operator_norm_specification. Qed.

(** Source for [aer_glued_operator_metric]: blueprint ce:center,
    eq:ce:geometry. Evaluation identifies the finite dimensional
    space of linear maps with the continuous operators. *)
Lemma aer_glued_operator_metric : is_real_norm ON.
Proof.
pose E := hom_of_linear (linear_id H).
have law : @is_continuous_operator_space R X Y NX NY H E ON.
  constructor.
  - by move=> f g.
  - move=> F; exists (ON F); split.
    + exact (norm_operator_nonnegative (aer_glued_operator_laws F)).
    + exact (norm_operator_bound (aer_glued_operator_laws F)).
  - by move=> F _; exists F.
  exact: aer_glued_operator_laws.
exact (@continuous_operator_norm_is_norm R X Y H NX NY gy E ON law).
Qed.

Local Notation gh := aer_glued_operator_metric.

(** Source for [aer_glued_operator_control]: blueprint ce:center,
    eq:ce:geometry. Choose one neighbourhood on which the map
    and its derivative are Lipschitz and the derivative is bounded. *)
Theorem aer_glued_operator_control (F : X -> Y) (a : X) :
  norm_class gx gy setT F 2%N ->
  exists (D : X -> H) (C r : R),
    [ /\ 0 < C, 0 < r,
      (forall x, has_norm_differential NX NY setT F x (D x)),
      (forall y, NX (y-a) < r -> ON (D y) <= C) &
      forall x y, NX (x-a) < r -> NX (y-a) < r ->
        NY (F x-F y) <= C*NX (x-y) /\ ON (D x-D y) <= C*NX (x-y) ].
Proof.
move=> cf.
have [D [cd df]] := @aer_derivative_field R X Y NX NY gx gy ON gh
  aer_glued_operator_laws setT F 1 cf.
have [K [s [kp [sp [_ lip]]]]] := @norm_class_one_local_lipschitz R X Y NX NY
  gx gy setT F a I ((norm_class_firstP gx gy setT F).1
    (norm_class_lower (leqnSn 1) cf)).
have [B [t [bp [tp [_ dlip]]]]] := @norm_class_one_local_lipschitz R X H NX ON
  gx gh setT D a I ((norm_class_firstP gx gh setT D).1 cd).
pose C := K+B+ON (D a)+B*t.
have da := real_seminorm_nonnegative gh.1 (D a).
have bt := mulr_gt0 bp tp.
have cb : B <= C by rewrite /C; lra.
have ck : K <= C by rewrite /C; lra.
exists D,C,(Num.min s t); split.
- exact (lt_le_trans bp cb).
- by rewrite lt_min sp tp.
- by move=> x; exact (df _ I).
- move=> y; rewrite lt_min=> /andP[_ yt].
  have at0 : NX (a-a) < t by rewrite subrr (real_seminorm_zero gx.1).
  have tri := real_seminorm_triangle gh.1 (D y-D a) (D a).
  rewrite subrK in tri.
  have bd := le_trans (dlip _ _ yt at0) (ler_wpM2l (ltW bp) (ltW yt)).
  by rewrite /C; lra.
move=> x y; rewrite !lt_min=> /andP[xs xt] /andP[ys yt].
have hn := real_seminorm_nonnegative gx.1 (x-y).
exact (conj (le_trans (lip _ _ xs ys) (ler_wpM2r hn ck))
  (le_trans (dlip _ _ xt yt) (ler_wpM2r hn cb))).
Qed.
End GluedOperator.
