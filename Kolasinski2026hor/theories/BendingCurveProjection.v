(** MK2, Lemma 3.9. Orthogonal decomposition about the
    initial unit tangent gives the transverse velocity bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import TensorUP Bilinear Hom RealNormUP NormDifferentialUP
  GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner LinearGroupTopology
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  CircularCosineReflection CircularSineOrder CircularChordLengths.
From MK2 Require Import PositiveCosineZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BendingCurveProjection.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation pi := (@mk2_pi R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation hb := (circular_trig_basic ht).

(** The longitudinal component is evaluation on the initial tangent. *)
Definition mk2_longitudinal_map (u : E) : Hom E R^o :=
  @HomMap R E R^o (fun x => B x u) (introT (asboolP _)
    (fun a x y => eq_trans (bilDl (inner_bilinear hP) _ _ _)
      (congr1 (fun z => z+B y u) (bilZl (inner_bilinear hP) a x u)))).

(** The map to the hyperplane orthogonal to u in Lemma 3.9. *)
Definition mk2_transverse_projection (u : E) : Hom E E :=
  hom_identity E - euclidean_rank_one_hom u u.

Lemma mk2_transverse_projectionE (u x : E) :
  mk2_transverse_projection u x = x - (B x u)*:u.
Proof.
by rewrite /mk2_transverse_projection (linB (hom_eval_linear x)) hom_identityE.
Qed.

(** For a unit tangent this is the orthogonal projection S_natural.
    Its value is in S and its remainder is orthogonal to all of S. *)
Lemma mk2_transverse_projection_orthogonal (u x : E) : N u= 1 ->
  B u (mk2_transverse_projection u x)=0 /\
  forall y, B u y=0 -> B (x-mk2_transverse_projection u x) y=0.
Proof.
move=> hu; have huu : B u u= 1 by rewrite -(inner_norm_sqr hP u) hu expr1n.
rewrite mk2_transverse_projectionE; split.
- rewrite (bilBr (inner_bilinear hP)) (bilZr (inner_bilinear hP)) huu.
  change (B u x - B x u * 1=0).
  by rewrite mulr1 (inner_symmetric hP u x) subrr.
- move=> y hy; by rewrite opprB addrC subrK (bilZl (inner_bilinear hP)) hy scaler0.
Qed.

(** The Pythagorean identity in the printed velocity proof. *)
Lemma mk2_transverse_projection_pythagoras (u x : E) : N u= 1 ->
  N x ^+ 2 = (B x u)^+2 + N (mk2_transverse_projection u x)^+2.
Proof.
move=> hu; have huu : B u u= 1 by rewrite -(inner_norm_sqr hP u) hu expr1n.
pose P := mk2_transverse_projection u x.
have hEq : (B x u)*:u + P=x by rewrite /P mk2_transverse_projectionE addrC subrK.
have hOr : B u P=0 := (mk2_transverse_projection_orthogonal x hu).1.
have hCross : B ((B x u)*:u) P=0 by rewrite (bilZl (inner_bilinear hP)) hOr scaler0.
have hSum := inner_sum_square hP ((B x u)*:u) P.
rewrite hEq hCross !addr0 (inner_scale_square hP (B x u) u) huu mulr1 in hSum.
by rewrite !inner_norm_sqr.
Qed.

Lemma mk2_bending_projection_bounds (u : E) : N u= 1 ->
  norm_bounded_linear N (fun x : R^o => `|x|) (mk2_longitudinal_map u) /\
  norm_bounded_linear N N (mk2_transverse_projection u).
Proof.
move=> hu; split; exists 1; split; try exact ler01; move=> x; rewrite mul1r.
- change (`|B x u| <= N x).
  by have h := inner_cauchy hP x u; rewrite hu mulr1 in h.
- rewrite -(ler_sqr (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _))
    (mk2_transverse_projection_pythagoras x hu) lerDr.
  exact: sqr_ge0.
Qed.

(** The quarter-turn inequalities used to take the nonnegative
    square roots of the two squared velocity components. *)
Lemma mk2_bending_quarter_turn (t : R) : 0 <= t -> t <= pi/2 ->
  t <= pi /\ 0 <= c t /\ c t <= 1 /\ 0 <= s t.
Proof.
move=> ht0; rewrite mk2_piE=> hQuarter.
pose p := @CircularTrigonometry.half_period R.
have hp : 0 < p := real_trigonometry_pi_positive hb.
have hQuarterP : p/2 <= p by lra.
have hP := le_trans hQuarter hQuarterP.
split; first exact hP.
split.
- have h := @circular_cosine_weak_decrease R t (p/2) ht0 hQuarter hQuarterP.
  by rewrite circular_cosine_quarter_turn in h.
- split; first exact: le_trans (ler_norm _) (real_cosine_bound hb t).
  exact: circular_sine_nonnegative_semicircle ht0 hP.
Qed.

Lemma mk2_bending_transverse_velocity (u v : E) (t : R) :
  N u= 1 -> N v= 1 -> 0 <= t -> t <= pi/2 -> c t <= B v u ->
  N (mk2_transverse_projection u v) <= s t.
Proof.
move=> hu hv ht0 hQuarter hC.
have [_ [hC0 [_ hS]]] := mk2_bending_quarter_turn ht0 hQuarter.
have hSq : (c t)^+2 <= (B v u)^+2 by rewrite (ler_sqr hC0 (le_trans hC0 hC)).
have hPyth := mk2_transverse_projection_pythagoras v hu.
rewrite hv expr1n in hPyth.
have hCircle := circular_trig_unit ht t.
rewrite -(ler_sqr (inner_norm_nonnegative hP _) hS).
by rewrite !expr2 in hSq hPyth hCircle *; nra.
Qed.
End BendingCurveProjection.
