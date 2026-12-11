(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Countably many ordinary approximation currents are admissible
    at the same translation after the rotation-dilation chart. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentSpaces
  CurrentMassSealed CurrentIntegrationCriterion EuclideanLebesgueDimensions
  CubicalRetractionSymmetry DeformationTheoremTranslation
  IntegralGeometricDeformationMap MeasurePushforward MeasureAlmostUP
  NuDeformationTranslationIntegral NuDeformationPairedTranslationAdmissible
  NuDeformationIntegralGeometricTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricChartFamilies.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation Ma p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation rep p :=
  (@is_integration_representable_current R h2 n p Full hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation cube := (@cubical_unit_cube R n).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation vol p T hR := (@deformation_variation R h2 n p T hR).
Local Notation wt p T hR := (W (measure_pushforward Phi (vol p T hR)) p).

(** Source for [nu_deformation_integral_geometric_chart_finite_almost]:
    the 4.2.7 finite-mean estimate in Federer, p. 404, holds for
    the transported ordinary variation in 4.2.13, p. 410. *)
Lemma nu_deformation_integral_geometric_chart_finite_almost p
    (T : C p) (hR : rep p T) :
  (p <= n)%N -> (Ma p T < +oo)%E ->
  measure_almost_everywhere_on Leb cube [set a | (wt p T hR a < +oo)%E].
Proof.
move=> hp hFin.
have [hm hr] := deformation_variation_laws hR.
have [hM [hrI he]] := @nu_deformation_integral_geometric_chart_radon R n
  g gi hg hgi hgK hgiK eps heps (vol p T hR) hm hr.
apply: (@nu_deformation_weighted_integral_finite_almost R n p
  (measure_pushforward Phi (vol p T hR)) hp hM hrI).
by rewrite he deformation_variation_total.
Qed.

(** Source for [nu_deformation_integral_geometric_chart_family_almost]:
    the countable simultaneous admissibility in Federer 4.2.26,
    p. 431, with the chart of 4.2.13, p. 410. The members can
    have different degrees at most the ambient dimension. *)
Lemma nu_deformation_integral_geometric_chart_family_almost
    (p : nat -> nat) (Ts : forall i, C (p i))
    (hR : forall i, rep (p i) (Ts i)) :
  (forall i, (p i <= n)%N) -> (forall i, (Ma (p i) (Ts i) < +oo)%E) ->
  measure_almost_everywhere_on Leb cube
    [set a | forall i, (wt (p i) (Ts i) (hR i) a < +oo)%E].
Proof.
move=> hp hM.
apply: nu_deformation_countable_cubical_event => i.
exact: (nu_deformation_integral_geometric_chart_finite_almost
  (hR i) (hp i) (hM i)).
Qed.
End NuGeometricChartFamilies.
