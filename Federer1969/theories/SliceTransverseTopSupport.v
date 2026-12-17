(** Federer (1969), 4.3.11, p. 449: the top coefficient of
    the compact chart vanishes almost everywhere off the
    chart's compact carrier. Use 4.1.7, p. 358, the density
    of 2.4.10, p. 85, and the zero-integral criterion of
    2.4.14, p. 88. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric ExteriorGrading
  InnerOwnNormTopology CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion CurrentCoefficientNorms
  CurrentDensityUP CurrentDensityAction CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP TopologicalBorel MeasureDensity MeasureIntegralUP MeasureNonnegativeZero
  SummableRealFunctionUP SummableDensityMass RealSubsetIntegralGraph
  PartialExtendedOrderLoci PartialFunctionUP PartialFunctionBasic
  SliceTransverseCompactDensityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TopSupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N d : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R N))).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C := (@full_current_space R h2 N d).
Local Notation Leb := (@euclidean_lebesgue_measure R N).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R N).
Local Notation VN := (@current_vector_mass R h2 N d).
Local Notation hVN := (@current_vector_mass_real_norm R h2 N d).
Variables (raw : X->exterior_power X d) (T:C).
Variable hT : @is_integration_representable_current R h2 N d U hU T.
Local Notation spt := (@current_support R h2 N U hU d T).
Local Notation mu := (@CurrentOpenAmbientVariation.value R h2 N d U hU T hT).
Hypotheses (hField : @is_locally_integrable_current_density R h2 N d Leb raw)
  (hAction : @is_current_density_action R h2 N d Leb raw T)
  (hSpt : @compact XT spt)
  (hSum : is_measure_summable Leb (real_total_integrand (fun x=>VN (raw x)))).
Variable K : set XT.
Hypotheses (hK : closed K) (hTK : spt `<=` K).

(** Source for [slice_transverse_top_support]: the raw
    coefficient of the chart in Federer 4.3.11, p. 449, is
    zero a.e. on the complement of the compact chart carrier. *)
Theorem slice_transverse_top_support :
  measure_almost_everywhere_on Leb (~` K) [set x | raw x=0].
Proof.
pose A := (~` K).
pose g x := VN (raw x).
pose G x := if pselect (A x) then g x else 0.
have hAB : @borel_set XT A := open_borel_set (closed_openC hK).
have hAI := (@inner_own_norm_borel_iff R X (@euclidean_inner_product R N)
  (@euclidean_inner_productP R N) A).2 hAB.
have hM := @borel_regular_borel_measurable R IT Leb hLeb (@euclidean_lebesgue_borel_regular R N) A hAI.
have hSub : A `<=` (~` spt) by move=> x hx hxT; exact: hx (@hTK x hxT).
have hCarried := @current_open_ambient_variation_carried R h2 N d U hU T hT.
have hm := @current_open_ambient_variation_measure R h2 N d U hU T hT.
have h0 : mu A=0%E.
  have h := @measure_mono R XT mu hm A (~` spt) hSub.
  rewrite hCarried in h.
  by apply/eqP; rewrite eq_le h (measure_nonnegative hm A).
have eV := @slice_transverse_compact_density_variation R h2 N d raw T hT hField hAction hSpt hSum.
have hI := @summable_density_measurable_mass R X Leb hLeb (real_total_integrand g) A hSum hM.
rewrite -eV h0 in hI.
have hOn x : A x -> g x=G x by move=> hx; rewrite /G; case: pselect.
have hOff x : ~A x -> G x=0 by move=> hx; rewrite /G; case: pselect.
have hI0 := (@real_subset_integral_total R X Leb A g G 0%E
  (fun x hx=>esym (@hOn x hx)) hOff).1 hI.
have hG0 y : 0<=G y.
  rewrite /G; case: (pselect (A y))=> h.
  - exact: (real_seminorm_nonnegative hVN.1 _).
  exact: lexx 0.
have hNonneg : measure_almost_everywhere Leb (partial_extended_nonnegative_locus (real_total_integrand G)).
  have e : (~` partial_extended_nonnegative_locus (real_total_integrand G))=set0.
    apply/seteqP; split=> x; last by [].
    move=> hx; apply: hx.
    exists (G x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite lee_fin; exact: hG0.
  rewrite /measure_almost_everywhere e.
  exact: (measure_empty hLeb).
have hAE := @nonnegative_integral_zero_almost_equal R X Leb hLeb _ hI0 hNonneg.
apply: (measure_almost_everywhere_on_implication Leb _ _).2.
apply: (@measure_almost_everywhere_mono R X Leb hLeb _ _ _ hAE)=> x [a [ha hb]] hx.
have ea : (G x)%:E=a := (real_total_integrand_graph G x a).1 ha.
have eb : a=0%E := esym hb.
have eG : G x=0 := EFin_inj (etrans ea eb).
exact: (hVN.2 (raw x) (etrans (@hOn x hx) eG)).
Qed.
End TopSupport.
