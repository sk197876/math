(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The scalar normal flux uses the component of the projected
    radial vector orthogonal to the radial vector itself. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialProjection.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).

(** Source for [aer_tilt_form]: blueprint lt:curvedvariation.
    Both arguments in the horizontal block lie in the tangent space
    of the centre. We define the form on the ambient space. *)
Definition aer_tilt_form (T : G) (v w : V) :=
  B (v-P T v) (w-P T w).

(** Source for [aer_radial_defect]: blueprint in:new-variables.
    Evaluation of the horizontal defect on the radial vector v. *)
Definition aer_radial_defect (T : G) (v : V) := aer_tilt_form T v v.

(** Source for [aer_radial_factor]: blueprint in:new-variables.
    At v = 0 division by zero gives the value one for the factor.
    The normal displacement vanishes on the central fibre. *)
Definition aer_radial_factor (T : G) (v : V) :=
  1-aer_radial_defect T v/(N v)^+2.

Variable T : G.
Local Notation b := (aer_radial_defect T).
Local Notation h := (aer_radial_factor T).

(** Source for [aer_tilt_formE]: blueprint lt:curvedvariation,
    the horizontal projection block. Use Allard (1972), 2.3(1), p. 422. *)
Lemma aer_tilt_formE (v w : V) :
  aer_tilt_form T v w = B v w - B (P T v) w.
Proof.
have proj := projection_grassmannP T.
rewrite /aer_tilt_form (bilBl hb) !(bilBr hb) (allard_2_3_1 proj)
  (orthogonal_projector_symmetric proj) subrr subr0.
by [].
Qed.

(** Source for [aer_tilt_form_cauchy]: blueprint in:frequency,
    eq:in:radialreplacement. *)
Lemma aer_tilt_form_cauchy (v w : V) :
  (aer_tilt_form T v w)^+2 <= b v * b w.
Proof. exact: (inner_cauchy_squared hB (v-P T v) (w-P T w)). Qed.

(** Source for [aer_radial_defect_bounds]: blueprint in:new-variables.
    The radial defect is the square of a projection length. *)
Lemma aer_radial_defect_bounds (v : V) :
  0 <= b v <= N v ^+ 2.
Proof.
apply/andP; split; first exact: inner_nonnegative hB _.
rewrite /aer_radial_defect aer_tilt_formE inner_norm_sqr.
have proj := projection_grassmannP T.
have low := inner_nonnegative hB (P T v); rewrite (allard_2_3_1 proj) in low.
lra.
Qed.

(** Source for [aer_radial_factor_bounds]: blueprint in:new-variables.
    There is no lower bound for the length of v in this estimate. *)
Lemma aer_radial_factor_bounds (v : V) : 0 <= h v <= 1.
Proof.
rewrite /aer_radial_factor.
case: (eqVneq v 0)=> [->|nz]; first by rewrite inner_norm0 expr0n /= invr0 mulr0 subr0 ler01 lexx.
have pos : 0 < N v by rewrite inner_norm_gt0.
have /andP[lo hi] := aer_radial_defect_bounds v.
have upper : b v / (N v)^+2 <= 1 by rewrite ler_pdivrMr ?exprn_gt0 // mul1r.
have lower := divr_ge0 lo (sqr_ge0 (N v)).
by apply/andP; split; lra.
Qed.

(** Source for [aer_radial_projection_identity]: blueprint in:frequency,
    eq:in:heightidentity. The derivative of rho tested against the
    projected radial field contributes exactly rho times h. *)
Lemma aer_radial_projection_identity (v : V) :
  B (P T v) v = h v * (N v)^+2.
Proof.
rewrite /aer_radial_factor /aer_radial_defect aer_tilt_formE.
case: (eqVneq v 0)=> [->|nz].
- by rewrite (bil0r hb) inner_norm0 expr0n /= mulr0.
have pos : 0 < N v by rewrite inner_norm_gt0.
by rewrite mulrBl mul1r divfK ?gt_eqF ?exprn_gt0 // inner_norm_sqr; ring.
Qed.

(** Source for [aer_orthogonal_radial_square]: blueprint in:frequency,
    eq:in:normalflux. Removing the radial component gives the exact
    product of the defect and the factor h. *)
Lemma aer_orthogonal_radial_square (v : V) :
  B (P T v - h v *: v) (P T v - h v *: v) = b v * h v.
Proof.
have proj := projection_grassmannP T.
rewrite (bilBl hb) !(bilBr hb) (allard_2_3_1 proj)
  (inner_scaler hB) (inner_scalel hB) (inner_scale_square hB)
  (inner_symmetric hB v (P T v)).
rewrite /aer_radial_defect aer_tilt_formE aer_radial_projection_identity -(inner_norm_sqr hB).
ring.
Qed.

(** Source for [aer_normal_flux_square]: blueprint in:frequency,
    eq:in:normalflux. The normal displacement z is orthogonal to v.
    The estimate retains constant one also when h vanishes. *)
Theorem aer_normal_flux_square (v z : V) :
  B z v = 0 -> (B z (P T v))^+2 <= b v * ((N z)^+2*h v).
Proof.
move=> normal.
have bound := inner_cauchy_squared hB z (P T v - h v *: v).
by rewrite (bilBr hb) (inner_scaler hB) normal mulr0 subr0
  aer_orthogonal_radial_square mulrCA -(inner_norm_sqr hB) in bound.
Qed.
End RadialProjection.
