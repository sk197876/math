(** Federer (1969), 4.2.13, p. 410, as used in 4.2.26, p. 431.
    After rotation and dilation, choose one translation for the
    whole modular variation, its part outside the null set, the
    boundary variation, and the approximation-error requirements. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom InnerNorm GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  EuclideanAdditiveGroup
  IsotropyGroupTopology TopologicalBorel BorelRegularMeasureUP NonnegativeSum
  BorelRegularRestriction RadonBorelRegularity RadonMeasureUP
  RadonProperPushforward StructureEuclideanFiniteRadon
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureAlmostUP
  PushforwardIntegral PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition
  MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP
  CubicalRetractionSymmetry CubicalRetractionIntegralWeight
  IntegralGeometricDeformationMap
  IntegralGeometricDeformationChoice NuDeformationTranslation
  NuDeformationTranslationIntegral NuDeformationWeightedConvergenceCommon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricTranslation.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation cube := (@cubical_unit_cube R n).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation image mu := (measure_pushforward Phi mu).
(** Source for [finite_radon]: the three finite Radon measures
    required in the translation averaging of Federer 4.2.13, p. 410. *)
Local Definition finite_radon (mu : set ET -> \bar R) : Prop :=
  is_measure mu /\ is_radon_measure mu /\ (mu setT < +oo)%E.

(** Source for [nu_deformation_integral_geometric_chart_radon]:
    the transported Radon measures in the choice of a, Federer
    4.2.13, p. 410, with unchanged total mass by 2.2.17, p. 72. *)
Lemma nu_deformation_integral_geometric_chart_radon (mu : set ET -> \bar R) :
  is_measure mu -> is_radon_measure mu ->
  is_measure (image mu) /\ is_radon_measure (image mu) /\
  image mu setT = mu setT.
Proof.
move=> hm hr; split; first exact: measure_pushforward_is_measure hm.
split; last by rewrite /measure_pushforward preimage_setT.
apply: (@proper_continuous_radon_pushforward R ET ET mu hm hr Phi).
- exact: metric_hausdorff.
- exact: euclidean_locally_compact.
- exact: (integral_geometric_chart_continuous hg heps).
exact: (integral_geometric_chart_proper hgi hgK hgiK heps).
Qed.

(** Source for [nu_deformation_integral_geometric_exterior_radon]:
    the finite variation outside the compact E in the three-measure
    choice of Federer 4.2.13, p. 410, is Radon on the ambient space. *)
Lemma nu_deformation_integral_geometric_exterior_radon
    (mu : set ET -> \bar R) (K : set ET) :
  finite_radon mu -> closed K -> finite_radon (measure_restrict mu (~` K)).
Proof.
move=> [hm [hr hM]] hK.
have hBO : borel_set (~` K) := open_borel_set (closed_openC hK).
have hB := borel_regular_restrict_borel hm (radon_borel_regular hm hr) hBO.
have hR := measure_restrict_is_measure hm (~` K).
have hFin : (measure_restrict mu (~` K) setT < +oo)%E.
  rewrite /measure_restrict setIT.
  exact: le_lt_trans (measure_mono hm (subsetT _)) hM.
by split=> //; split=> //;
  exact: structure_euclidean_finite_borel_radon hR hB hFin.
Qed.

(** Source for [nu_deformation_integral_geometric_chart_errors]:
    the approximation error series in Federer 4.2.26, pp. 426 and
    431, retain their total-boundedness after the chart of 4.2.13. *)
Lemma nu_deformation_integral_geometric_chart_errors d errors :
  @nu_deformation_error_series R n d errors ->
  @nu_deformation_error_series R n d (fun j i => image (errors j i)).
Proof.
move=> hErr j; have [hd [hR hFin]] := hErr j.
have hL i := nu_deformation_integral_geometric_chart_radon
  (hR i).1 (hR i).2.
split=> //; split; first by move=> i; exact: conj (hL i).1 (hL i).2.1.
have e : (fun i => image (errors j i) setT) = (fun i => errors j i setT).
  by apply: funext=> i; exact: (hL i).2.2.
by rewrite e.
Qed.

(** Source for [nu_deformation_integral_geometric_translation_choice]:
    the three-measure choice in Federer 4.2.13, p. 410, with the
    admissible approximation-error and convergence conditions needed
    for the modular extension in 4.2.26, p. 431. *)
Theorem nu_deformation_integral_geometric_translation_choice j
    (rho sigma : set ET -> \bar R) (K N P : set ET) d errors :
  (j.+1 <= n)%N -> finite_radon rho -> finite_radon sigma -> closed K ->
  @nu_deformation_error_series R n d errors -> Leb N = 0%E ->
  measure_almost_everywhere_on Leb cube P ->
  exists a, ~ N a /\ cube a /\ P a /\
    (W (image rho) j.+1 a <= (3 * 'C(n, j.+1))%:R%:E * rho setT)%E /\
    (W (image (measure_restrict rho (~` K))) j.+1 a <=
      (3 * 'C(n, j.+1))%:R%:E * rho (~` K))%E /\
    (W (image sigma) j a <= (3 * 'C(n, j))%:R%:E * sigma setT)%E /\
    (forall k, (@nonnegative_sum R nat setT
      (fun i => W (image (errors k i)) (d k) a) < +oo)%E).
Proof.
move=> hmn hr hb hK hErr hN hP.
have hExt := nu_deformation_integral_geometric_exterior_radon hr hK.
pose measures (i : 'I_3) := if val i == 0%N then rho else
  if val i == 1%N then measure_restrict rho (~` K) else sigma.
pose degree (i : 'I_3) := if val i == 2%N then j else j.+1.
have hDegree i : (degree i <= n)%N.
  rewrite /degree; case: ifP=> _; last exact: hmn.
  exact: (ltnW (leq_ltn_trans (leqnn j) hmn)).
have hMeas i : finite_radon (measures i).
  by rewrite /measures; case: ifP=> // _; case: ifP.
have hChart i := nu_deformation_integral_geometric_chart_radon
  (hMeas i).1 (hMeas i).2.1.
have hRad i : finite_radon (image (measures i)).
  by split; first exact: (hChart i).1; split; [exact: (hChart i).2.1 |
    rewrite (hChart i).2.2; exact: (hMeas i).2.2].
have hErr' := nu_deformation_integral_geometric_chart_errors hErr.
have [a [hA0 [ha [hPa [hGood hSeries]]]]] :=
  nu_deformation_good_translation_on_event hDegree hRad hErr' hN hP.
exists a; do 3!split=> //.
split.
  have := (hGood ord0).1.
  by rewrite (hChart ord0).2.2 /degree /measures /=.
split.
  have := (hGood (lift ord0 ord0)).1.
  rewrite (hChart (lift ord0 ord0)).2.2 /degree /measures /=.
  by rewrite /measure_restrict setIT.
split; last exact: hSeries.
pose i : 'I_3 := lift ord0 (lift ord0 ord0).
have := (hGood i).1.
by rewrite (hChart i).2.2 /degree /measures /i /=.
Qed.
(** Source for [nu_deformation_integral_geometric_chart_integral]:
    the 2.4.18 transformation formula for the chart variation
    used to choose the translation in Federer 4.2.13, p. 410. *)
Lemma nu_deformation_integral_geometric_chart_integral
    (mu : set ET -> \bar R) d (a : ET) :
  is_measure mu -> is_radon_measure mu ->
  is_measure_integral mu
    (partial_function_total
      (fun x : ET => @cubical_weight_power R n d (a + Phi x)))
    (W (image mu) d a).
Proof.
move=> hm hr.
have [hi [hir _]] := nu_deformation_integral_geometric_chart_radon hm hr.
pose w := partial_function_total (fun x : ET => @cubical_weight_power R n d
  (a + x)).
pose wt := partial_function_total (fun x : ET => @cubical_weight_power R n d
  (a + Phi x)).
have hEq x y : partial_function_graph (partial_function_precompose Phi w) x y
  <-> partial_function_graph wt x y.
  by [].
have hM : is_measure_measurable_function mu wt.
  apply: (@cubical_weight_power_measurable R n ET mu hm
    (fun x : ET => (a + Phi x : ET)) d).
    exact: radon_open_measurable hr.
  have hCont : continuous Phi := integral_geometric_chart_continuous hg heps.
  move=> x.
  exact (@continuous_comp ET ET ET Phi (euclidean_translation a) x
    (hCont x) (@euclidean_translation_continuous R n a (Phi x))).
have hP := measurable_function_graph_equivalent
  (fun x y => iff_sym (hEq x y)) hM.
have hI := (nu_deformation_weighted_integral_laws d a hi hir).1.
have hU := (@measure_pushforward_integral_iff R ET ET mu hm Phi w hP _).2 hI.
exact: (measure_integral_graph_equivalent hEq hU).
Qed.
End NuGeometricTranslation.
