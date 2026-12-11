(** Federer (1969), 5.2.7, p. 542: actual finite integrals
    for the norm profiles on the unit sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness FiniteCoordinates RealNormUP NormMetric NormMetricContinuity
  NormClassOneUP NormClassZeroTopology NormCompactFunctionBound InnerNormTopologyAdapters
  NormDirectionalLimitation RealMetricBackground EuclideanSphereMeasurable
  TopologicalBorel BorelRegularMeasureUP HausdorffMeasure HausdorffClosedCoverAgreement HausdorffUnitSphereMass
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralComparison MeasurableFunctionUP
  MeasurableRealEmbedding MeasurableGraphEquivalence PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialZeroExtension BoundedSubsetSummability
  CharacteristicFunctionUP CharacteristicFunctionSealed RealSubsetIntegralGraph
  SummableRealFunctionUP ExtendedRealOrderTopology MeasureIntegralGraphEquivalence
  RealExponentialSealed RealExponentialLaws EssentialHomogeneityUP EssentialKernelHigherDilation
  HomogeneousPolynomialFunctions FiniteInnerSymmetricFormBounds NormClassInfinityPolynomial
  NormRegularity NormRegularityOperations NormOpenDomainLaws ContinuousMultilinearSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereProfileIntegral.
Variable R:realType.
Variable m:nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (inner_metric_space ip).
Local Notation M := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R T (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R T (m-1)).
Local Notation S := ([set x:X|N x = 1]).
Variable V:lmodType R.
Variable NV:V->R.
Hypothesis hNV:is_real_norm NV.

(** Source for [kernel_sphere_profile_integral]: Federer 5.2.7,
    p. 542, the norms of the two original profiles have finite
    integrals on the unit sphere. Any field continuous on an
    open neighbourhood of that sphere has this property. *)
Theorem kernel_sphere_profile_integral (A:set X) (f:X->V) :
  (0<m)%N -> S `<=` A -> norm_class_zero N NV A f ->
  exists q:R, is_measure_subset_integral H S (real_total_integrand (fun x=>NV (f x))) q%:E.
Proof.
move=>hDim hA hF.
pose g x := if pselect (S x) then NV (f x) else 0.
have hS := @euclidean_norm_sphere_hausdorff_measurable R m (m-1) 1.
have hOm : @open M A := @norm_class_zero_domain_open R X V N NV hN A f hF.
have hProof : is_measure_measurable_function H (partial_function_total (fun x=>(g x:real_line_metric R))).
  constructor; first by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hH.
  move=>O hO.
  pose W : set M := [set x|A x /\ O (NV (f x))].
  have hW : @open M W.
    rewrite openE=>x [hx hFx].
    have hNearA : nbhs (x:M) A by move:hOm; rewrite openE; exact: (fun h=>h x hx).
    have hNearO : nbhs (NV (f x):real_line_metric R) O by move:hO; rewrite openE; exact: (fun h=>h _ hFx).
    have hC := @norm_class_zero_continuous_at R X V N NV hN hNV A f x hF hx.
    have hNf := @real_norm_metric_norm_continuous R V NV hNV.
    have hNC := continuous_comp hC (hNf (f x:real_norm_metric_space hNV)).
    exact: filterI hNearA (hNC O hNearO).
  have hW' : @open T W := (inner_norm_openP ip W).2 hW.
  have hMeasW := @borel_regular_borel_measurable R T H hH (@hausdorff_measure_borel_regular R T (m-1))
    W (open_borel_set hW').
  have hMeas := @measure_measurable_intersection R X H hH S W hS hMeasW.
  rewrite partial_function_total_preimage.
  case:(pselect (O 0))=>hZero.
  - have hEq : [set x:X|O (g x)] = (S `&` W) `|` ~` S.
      apply: funext=>x; apply: propext.
      change (O (g x) <-> (S x /\ W x) \/ ~S x).
      rewrite /g; split.
      + case: (pselect (S x))=>hx hG; [left; exact: (conj hx (conj (hA x hx) hG))|by right].
      + move=>[[hx [_ hG]]|hNot]; case: (pselect (S x))=>u; try contradiction; assumption.
    change (measure_measurable H [set x:X|O (g x)]).
    rewrite hEq.
    exact: (@measure_measurable_union R X H hH _ _ hMeas (measure_measurable_complement hS)).
  - have hEq : [set x:X|O (g x)] = S `&` W.
      apply: funext=>x; apply: propext.
      change (O (g x) <-> S x /\ W x).
      rewrite /g; split.
      + case: (pselect (S x))=>hx hG; first exact: (conj hx (conj (hA x hx) hG)).
        by exfalso; exact: hZero hG.
      + move=>[hx [_hA hG]]; case: (pselect (S x))=>u; [assumption|contradiction].
    change (measure_measurable H [set x:X|O (g x)]).
    by rewrite hEq.
have hBorel := @measurable_total_real_embedding R X H hH g hProof.
have hMeas : is_measure_measurable_function H (real_total_integrand g).
  apply: (measurable_function_graph_equivalent _ hBorel)=>x z.
  rewrite real_total_integrand_graph.
  change ((g x)%:E=z <-> (g x)%:E=z); reflexivity.
have hCompact := @finite_norm_unit_sphere_compact R X N hN m (@coordinate_basis R m) (@coordinate_basisP R m).
have [B [hB hBound]] := @norm_class_zero_compact_bounded R X V N NV hN hNV A S f hCompact hA hF.
have hFinite : (H S < +oo)%E by rewrite (@hausdorff_unit_sphere_mass R m hDim) ltry.
pose chi := @CharacteristicFunction.value R X S.
have hChi := @CharacteristicFunction.laws R X S.
have hBounded : measure_almost_everywhere H [set x|exists z:R,
    partial_function_graph (real_total_integrand g) x z%:E /\ `|z|<=B*chi x].
  apply: (@measure_almost_everywhere_mono R X H hH setT _ _ (measure_almost_everywhere_true hH))=>x _.
  exists (g x); split; first by apply/real_total_integrand_graph.
  rewrite /g; case: (pselect (S x))=>hx.
  - by rewrite /chi (characteristic_on_set hChi hx)
      (ger0_norm (real_seminorm_nonnegative hNV.1 _)) mulr1; exact: hBound.
  - by rewrite /chi (characteristic_off_set hChi hx) normr0 mulr0.
have [b hb] := @bounded_supported_partial_summable R X H (real_total_integrand g) S chi B
  hH hS hFinite hChi (ltW hB) hMeas hBounded.
exists b.
apply: (@real_subset_integral_total R X H S (fun x=>NV (f x)) g b%:E _ _).2 hb.
- move=>x hx; rewrite /g; by case: (pselect (S x))=>// hn; contradiction.
- move=>x hx; rewrite /g; by case: (pselect (S x))=>// hs; contradiction.
Qed.
End SphereProfileIntegral.

Section EssentialSphereProfiles.
Variable R:realType.
Variable m:nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R T (m-1)).
Local Notation S := ([set x:X|N x = 1]).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variable V:lmodType R.
Variable NV:V->R.
Hypothesis hNV:is_real_norm NV.
Variables K P Q:X->V.
Variable degree:R.

(** Source for [essential_kernel_sphere_profile_coefficients]: Federer
    5.2.7, p. 542, the original beta and gamma. The polynomial
    has a continuous symmetric coefficient on this finite source.
    The second profile agrees with K on the unit sphere because log 1=0. *)
Theorem essential_kernel_sphere_profile_coefficients :
  (0<m)%N -> norm_class_zero N NV punctured K ->
  kernel_logarithmic_polynomial degree P ->
  (forall x,x!=0 ->K x=RealExponential.logarithm (N x)*:P x+Q x) ->
  exists beta gamma:R,
    is_measure_subset_integral H S (real_total_integrand (fun x=>NV (P x))) beta%:E /\
    is_measure_subset_integral H S (real_total_integrand (fun x=>NV (Q x))) gamma%:E.
Proof.
move=>hDim hK hPoly hFormula.
have hSphere : S `<=` punctured.
  move=>x hx; change (N x = 1) in hx.
  change (is_true (x!=0)); by rewrite -(@real_norm_positive R X N hN.1 hN.2) hx ltr01.
have hP : norm_class_zero N NV setT P.
  apply: (norm_class_zeroP hN hNV setT P).1.
  case:hPoly=>[hZero|[k [_ [phi hPhi]]]].
  - apply: (@norm_class_domain_agreement R X V N NV hN hNV setT (fun _=>0) P 0%N _
      (@norm_class_constant R X V N NV hN hNV setT 0 0%N (fun x _=>norm_full_domain_interior N x))).
    by move=>x _; rewrite hZero.
  - have hBound := @finite_inner_symmetric_form_bounded R X V (@euclidean_inner_product R m)
      ip NV hNV.1 m (@coordinate_basis R m) (@coordinate_basisP R m) k phi.
    have hSmooth := @norm_class_infinity_sform_polynomial R X V N NV hN hNV
      (fun j=>@ContinuousMultilinear.space R j X V N NV hN hNV)
      (fun j=>@ContinuousMultilinear.evaluation R j X V N NV hN hNV)
      (fun j=>@ContinuousMultilinear.norm R j X V N NV hN hNV)
      (fun j=>@ContinuousMultilinear.laws R j X V N NV hN hNV)
      setT (fun x _=>norm_full_domain_interior N x) k phi hBound.
    apply: (@norm_class_domain_agreement R X V N NV hN hNV setT (sform_polynomial_value phi) P 0%N _ (hSmooth 0%N)).
    by move=>x _; rewrite hPhi.
have [beta hb] := @kernel_sphere_profile_integral R m V NV hNV setT P hDim (fun _ _=>Logic.I) hP.
have [gamma hc] := @kernel_sphere_profile_integral R m V NV hNV punctured K hDim hSphere hK.
exists beta,gamma; split; first exact hb.
apply: (measure_integral_graph_equivalent _ hc)=>x y.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
have hSame : S x -> K x=Q x.
  move=>hx; have h := hFormula x (hSphere x hx).
  by rewrite (hx : N x = 1) real_logarithm_one scale0r add0r in h.
split=>[[[hx hy]|hOff]|[[hx hy]|hOff]]; try by right.
- by left; split=>//; rewrite -hSame.
- by left; split=>//; rewrite hSame.
Qed.

(** Source for [essential_kernel_sphere_dilate_integral]: Federer
    5.2.7, p. 542, at each positive radius the dilated kernel
    norm is integrable on the unit sphere. *)
Theorem essential_kernel_sphere_dilate_integral (r:R) :
  (0<m)%N -> 0<r -> norm_class_zero N NV punctured K ->
  exists b:R, is_measure_subset_integral H S (real_total_integrand (fun x=>NV (K (r*:x)))) b%:E.
Proof.
move=>hDim hr hK.
have hSphere : S `<=` punctured.
  move=>x hx; change (N x = 1) in hx.
  change (is_true (x!=0)); by rewrite -(@real_norm_positive R X N hN.1 hN.2) hx ltr01.
apply: (@kernel_sphere_profile_integral R m V NV hNV punctured (fun x=>K (r*:x)) hDim hSphere).
move=>x hx; split; first exact: (@essential_kernel_punctured_interior R X N hN x hx).
move=>e he.
have hx' := @kernel_positive_dilation_nonzero R X N hN x r hx hr.
have [d [hd hNear]] := (hK (r*:x) hx').2 e he.
exists (d/r); split; first by rewrite divr_gt0.
move=>y hy hNy.
rewrite scalerDr.
apply: hNear.
- rewrite -scalerDr; exact: (@kernel_positive_dilation_nonzero R X N hN (x+y) r hy hr).
- rewrite (real_seminorm_scale hN.1) (gtr0_norm hr) mulrC.
  by move:hNy; rewrite ltr_pdivlMr.
Qed.
End EssentialSphereProfiles.
