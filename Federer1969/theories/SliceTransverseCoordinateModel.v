(** Federer (1969), 4.3.11, p. 449: the weighted top current
    in a projection chart has an actual slice at the prescribed
    level. The signed coordinate density comes from 4.1.18,
    pp. 375–376, and constancy from 4.1.31(2), pp. 389–390.
    The fibre integral is the ball limit of 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormRegularity NormClassZeroTopology ScalarNormExtendedEmbedding HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric ExteriorGrading ExteriorHomogeneousProducts ExteriorMaps EuclideanTopScalarCoordinate
  AlternatingPairing EuclideanBlockCoordinates EuclideanBlockLinearMaps FiniteCoordinates FiniteExteriorPowers
  CurrentSpaces CurrentPointEvaluation CurrentIntegrationCriterion CurrentDegreeTransport
  CurrentOpenAmbientVariationSealed CurrentRectifiableSourceUP CurrentFlatLipschitzPushforwardSealed
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient TopCurrentAllDegreeConstancy
  FlatCurrentsUP SmoothCompactSet LipschitzUP LipschitzBasic BorelFunctionUP BorelFunctionBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP SummableRealFunctionUP
  RealMetricBackground EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MapSliceDefinition SliceTransverseWeight SliceTransverseBoundedTopChart
  SliceTransverseCoordinateWeight SliceTransverseChartSlice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateModel.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a q := (@current_space R h2 a (U a) (hU a) q).
Local Notation Dt a q := (@current_test_space R h2 a (U a) (hU a) q).
Local Notation cv a q := (@current_value R h2 a (U a) (hU a) q).
Local Notation tv a q := (@current_test_value R h2 a (U a) (hU a) q).
Local Notation Flat a q := (@is_flat_current R h2 a q (U a) (hU a)).
Local Notation Rep a q := (@is_integration_representable_current R h2 a q (U a) (hU a)).
Local Notation Leb a := (@euclidean_lebesgue_measure R a).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation top a := (e_lambda (@coordinate_basis R a) (ord_tuple a)).
Local Notation Tr a := (@current_degree_transport R h2 a (U a) (hU a) m d (addnC n k)).
Local Notation W0 := (@compact_summable_multivector_space R h2 m m (U m) (hU m)).
Local Notation D0 := (@compact_summable_multivector_current R h2 m m (U m) (hU m)).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m)).
Local Notation r xi x := (@euclidean_top_scalar_coordinate R h2 m (raw xi x)).
Variable (W : set (XT m)) (K : smooth_compact_set (hNX m) (U m)).
Hypotheses (hW : forall x,W x -> norm_domain_interior (NX m) W x)
  (hKW : smooth_compact_carrier K `<=` W).
Variable (f : E N->E n) (Psi : E m->E N) (J : E m->Hom (E m) (E N)).
Hypotheses (hf : @is_locally_metric_lipschitz R (XT N) (XT n) (U N) f)
  (hp : @is_locally_metric_lipschitz R (XT m) (XT n) (U m) p)
  (hPLip : @is_metric_lipschitz R (XT m) (XT n) (U m) p)
  (hLip : @is_metric_lipschitz R (XT m) (XT N) (U m) Psi)
  (hPsi : is_norm_class_one_field (NX m) (NX N) (U m) Psi J)
  (hAgree : forall x,W x -> p x=f (Psi x)).
Local Notation hImage := (fun (_ : E m) (_:True)=>Logic.I).
Local Notation hLocal := (@metric_lipschitz_is_local R (XT m) (XT N) (U m) Psi hLip).
Local Notation Push q := (@CurrentFlatLipschitzPushforward.value R h2 m N q
  (U m) (U N) (hU m) (hU N) Psi hImage hLocal).
Local Notation hPush q T hT := (@CurrentFlatLipschitzPushforward.laws R h2 m N q
  (U m) (U N) (hU m) (hU N) Psi hImage hLocal T hT).1.
Variable (Q : C m m) (hQ : Rep m m Q) (B : set (XT m)) (b c : R).
Variable (beta : E m->R) (z : E n).
Hypothesis hBeta : norm_class_zero (NX m) (fun u:R^o=>`|u|) (U m) beta.
Local Notation P0 T hT := (@slice_transverse_weight R h2 m m (U m) (hU m) T hT beta hBeta).
Local Notation P := (Tr m (P0 Q hQ)).
Local Notation E0 := [set x : E m | B x /\ beta x!=0].
Hypotheses (hPositive : (0<m)%N) (hQF : Flat m m Q)
  (hB : closed B) (hBoundary : @top_current_boundary_carried R h2 m Q B)
  (hb : 0<=b) (hc : 0<=c)
  (hCap : forall A,(@CurrentOpenAmbientVariation.value R h2 m m (U m) (hU m) Q hQ A
    <=b%:E*Leb m A)%E)
  (hBound : forall x,`|beta x|<=c) (hOff : forall x,~smooth_compact_carrier K x -> beta x=0)
  (hNull : Leb m E0=0%E) (hFibreNull : Leb k [set v | E0 (join (z,v))]=0%E).

(** Source for [slice_transverse_coordinate_model]: carry the
    bounded, locally constant signed density and its weighted
    coordinate fibre integral in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_coordinate_model :
  exists (xi : W0) (theta : E m->R) (hP : Flat m d P) (S : C N k),
    Q=D0 xi /\ is_borel_function (fun x : IT m=>(theta x:real_line_metric R)) /\
    measure_almost_everywhere_on (Leb m) (~` B) [set x | r xi x=theta x] /\
    (forall x,B x -> theta x=0) /\
    (forall x,~B x -> exists O : set (XT m), open O /\ O x /\ O `<=` (~` B) /\
      forall y,O y -> theta y=theta x) /\
    Flat N k S /\
    @is_map_slice_at R h2 N n k (U N) (hU N) f hf (Push d P hP) (hPush d P hP) z S /\
    forall psi : Dt N k, is_measure_integral (Leb k) (real_total_integrand
      (fun v=>(theta (join (z,v))*beta (join (z,v)))*pairing
        (exterior_power_map (hom_as_linear (hom_comp (J (join (z,v))) j)) k (top k))
        (tv N k psi (Psi (join (z,v)))))) (cv N k S psi)%:E.
Proof.
have [xi [theta [eQ [hThetaN [hCoeff [hVan [hTBound hConst]]]]]]] :=
  @slice_transverse_bounded_top_chart R h2 m Q hQ B b hQF hB hBoundary hb hCap.
have hTheta : is_borel_function (fun x : IT m=>(theta x:real_line_metric R)).
  exact: (borel_function_composition
    (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) hThetaN).
have hBetaC : continuous (fun x : IT m=>(beta x:real_line_metric R)).
  move=> x.
  apply: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)).
  exact: (continuous_comp
    (@norm_class_zero_continuous_at R (E m) R^o (NX m) (fun u:R^o=>`|u|)
      (hNX m) (@scalar_absolute_value_norm R) (U m) beta x hBeta Logic.I)
    (@ScalarNormExtendedEmbedding.scalar_norm_real_identity_continuous R (beta x))).
have hConst0 x : ~E0 x -> beta x!=0 -> exists O : set (IT m),
    open O /\ O x /\ forall y,O y -> theta y=theta x.
  move=> hx hb0.
  have hBx : ~B x by move=> h; exact: hx (conj h hb0).
  have [O [hO [hxO [_ hC]]]] := @hConst x hBx.
  have hOI : @open (IT m) O.
    exact: ((@continuousP (IT m) (XT m) id).1
      (@euclidean_distribution_inner_to_norm R m) O hO).
  by exists O.
have hEq : measure_almost_everywhere (Leb m)
    [set x | theta x*beta x=r xi x*beta x].
  have hC := (measure_almost_everywhere_on_implication (Leb m) _ _).1 hCoeff.
  have hE : measure_almost_everywhere (Leb m) (~` E0) by rewrite /measure_almost_everywhere setCK.
  apply: (@measure_almost_everywhere_mono R (E m) (Leb m) (euclidean_lebesgue_is_measure R m) _ _ _
    (measure_almost_everywhere_and (euclidean_lebesgue_is_measure R m) hC hE))=> x [hx hE0].
  change (theta x*beta x=r xi x*beta x).
  case: (eqP : reflect (beta x=0) (beta x==0))=> hBeta0.
  - by rewrite hBeta0 !mulr0.
  have hB0 : beta x!=0 by apply/eqP.
  have hBx : ~B x by move=> h; exact: hE0 (conj h hB0).
  by rewrite (hx hBx).
have hS0 (Q0 : C m m) (hR0 : Rep m m Q0) : Q0=D0 xi ->
    @is_current_rectifiable_source R h2 m d (U m) (hU m)
      (fun x=>(theta x*beta x)*:exterior_reindex (addnC n k) (top m)) (Tr m (P0 Q0 hR0)).
  move=> e; subst Q0.
  exact: (@slice_transverse_coordinate_weight_source R h2 m xi hR0 theta beta c hBeta hc hBound hEq d (addnC n k)).
have hP0 := @hS0 Q hQ eQ.
have [hP [S [hS [hAt hI]]]] :=
  @slice_transverse_chart_slice R h2 n k N W K hW hKW f Psi J hf hp hPLip hLip hPsi hAgree
    theta beta E0 b c z hPositive hb hc hTheta hBetaC hTBound hBound hOff hConst0 hFibreNull P hP0.
by exists xi,theta,hP,S; split=> //; split=> //; split=> //; split=> //; split=> //.
Qed.
End CoordinateModel.
