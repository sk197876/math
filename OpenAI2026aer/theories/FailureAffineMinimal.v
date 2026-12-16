(** OpenAI (2026), Lemma 7.2. Minimality in affine coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedJet GluedMean.
From OpenAI2026aer Require Import BaseDilation GluedMinimal FailureMinimal.
From Federer Require Import NormDifferentialLinear NormDifferentialSubtraction NormDifferentialLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureMinimalImage.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H* J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).


Variables (A : set (X m)) (f : E m -> E l).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Variables (s : R) (y : E m) (b : E l).
Local Notation D0 := (aer_base_dilation y s).
Local Notation B := (D0 @^-1` A).
Local Notation u := (fun z => s^-1 *: (f (y+s *: z)-b)).

(** Source for [aer_failure_minimal_image]: blueprint
    eq:ce:fit and eq:ce:physicalparameters. Translate the
    base point and the origin of the vertical coordinates
    before changing units. *)
Lemma aer_failure_minimal_image :
    0 < s -> minimal A f ->
    minimal [set z | A (y+s *: z)] u.
Proof.
move=> sp [F [M [D [[cf cm df dm dd] van]]]].
have eqn : (fun z : E m => y+s *: z) = D0.
  by apply: funext=> z; rewrite /aer_base_dilation addrC.
suff new : minimal B (fun z => s^-1 *: (f (D0 z)-b)).
  by rewrite -eqn in new.
exists (fun z => F (D0 z)),(fun z => s *: M (D0 z)),
  (fun z => s *: (s *: D (D0 z))).
split; last first.
  by move=> z hz; rewrite aer_failure_mean (van _ hz) scaler0.
split.
- exact (@aer_base_preimage_class R (E m) H (N m) (ON m l) (GN m) (GO m l)
    y s A F 2 cf).
- exact (norm_class_scale s (@aer_base_preimage_class R (E m) J (N m) OJ
    (GN m) GJ y s A M 1 cm)).
- move=> z hz.
  have der := @aer_base_preimage_differential R (E m) (E l) (N m) (N l)
    (GN m) (GN l) y s A f z _ (df _ hz).
  have db := norm_differential_constant (GN m) (GN l) b (norm_differential_interior der).
  have full := norm_differential_subtract (GN m) (GN l) der db.
  by have := norm_differential_scale (GN m) (GN l) s^-1 full;
    rewrite subr0 scalerA mulVf ?(gt_eqF sp) // scale1r.
- move=> z hz.
  exact (@aer_base_preimage_differential R (E m) H (N m) (ON m l)
    (GN m) (GO m l) y s A F z _ (dm _ hz)).
move=> z hz.
exact (norm_differential_scale (GN m) GJ s
  (@aer_base_preimage_differential R (E m) J (N m) OJ
    (GN m) GJ y s A M z _ (dd _ hz))).
Qed.
End FailureMinimalImage.

Section FailureAffineMinimal.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H* J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).


Variables (A : set (X m)) (f : E m -> E l).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).

(** Source for [aer_failure_affine_minimal]: blueprint
    eq:ce:fit and eq:ce:physicalparameters. The two
    affine changes give inverse bijections between the
    solutions of the minimal graph equations. *)
Theorem aer_failure_affine_minimal (s : R) (y : E m) (b : E l) :
    0 < s -> (minimal A f <->
      minimal [set x | A (y+s *: x)] (fun x => s^-1 *: (f (y+s *: x)-b))).
Proof.
move=> sp; split.
- exact (@aer_failure_minimal_image R m l T p q frame A f s y b sp).
move=> transformed.
have ip : 0 < s^-1 by rewrite invr_gt0.
have back := @aer_failure_minimal_image R m l T p q frame _ _ s^-1
  (-(s^-1 *: y)) (-(s^-1 *: b)) ip transformed.
have same x : y+s *: (-(s^-1 *: y)+s^-1 *: x) = x.
  by rewrite scalerDr scalerN !scalerA mulfV ?(gt_eqF sp) // !scale1r addrA subrr add0r.
have domain : [set x | A (y+s *: (-(s^-1 *: y)+s^-1 *: x))] = A.
  by apply/seteqP; split=> x /=; rewrite same.
have value : (fun x => (s^-1)^-1 *: (s^-1 *:
    (f (y+s *: (-(s^-1 *: y)+s^-1 *: x))-b) - -(s^-1 *: b))) = f.
  apply: funext=> x.
  by rewrite same opprK scalerBr subrK scalerA mulVf ?(gt_eqF ip) // scale1r.
by rewrite domain value in back.
Qed.
End FailureAffineMinimal.
