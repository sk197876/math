(** Federer (1969), 4.3.6, p. 443: in the target dimension
    induction, the iterated slices are integral on almost
    all sections. The joint integral-current condition is
    measurable in the real flat space, so Fubini applies. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanLebesgueDimensions StackedNormalSliceParameters
  SmoothCompactSet CurrentSpaces CurrentFlatNorm FlatCurrentsUP FlatCurrentSpaces
  IntegralCurrentClassesUP IntegralCurrentInclusions RectifiableCurrentBasic
  LipschitzUP LipschitzConstant LipschitzNeighbourhoodRetractUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionBasic
  PartialFunctionPreimages TopologicalBorel MeasurableFunctionBorel
  MeasureBijectionLaws CartesianMeasureAlmost ProductMeasure ProductSections
  MapSliceDefinition MapSliceImage SlicePropertiesFlatEndpoint
  SliceIntegralClassBorel SliceIntegralFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralInductionStep.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n v k : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full := (fun _ : X N => True).
Local Notation hFull :=
  (fun (x : X N) (_ : True) => @norm_full_domain_interior R (X N) (NX N) x).
Variable K : smooth_compact_set (hNX N) Full.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R (XT N) Full
  (smooth_compact_carrier K).
Local Notation C d := (@current_space R h2 N Full hFull d).
Local Notation Flat d := (@is_flat_current R h2 N d Full hFull).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d Full hFull K).
Local Notation Int d := (@is_integral_current_supported_in R h2 N Full hFull d K).
Local Notation inc := (@flat_current_inclusion R h2 N k Full hFull K).
Local Notation FT := (real_norm_metric_space
  (@flat_current_norm_is_norm R h2 N k Full hFull K)).
Local Notation Leb d := (@euclidean_lebesgue_measure R d).
Local Notation hLeb d := (euclidean_lebesgue_is_measure R d).
Local Notation prod := (product_measure (hLeb n) (hLeb v)).
Local Notation hp := (product_measure_is_measure (hLeb n) (hLeb v)).
Local Notation Slice d j f hf T hT := (@map_slice R h2 N d j Full hFull f hf T hT).
Local Notation join := (@euclidean_block_join R n v).
Local Notation m := (n+v)%N.
Variables (g : X N -> X v) (f : X N -> X m).
Hypothesis hg : @is_locally_metric_lipschitz R (XT N) (XT v) Full g.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT m) Full f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R (XT N) (XT m)
  (smooth_compact_carrier K) f L.

(** Source for [slice_integral_induction_step]: the product step in
    Federer 4.3.6, p. 443. The theorem of 4.3.5 supplies the
    equality at almost every pair. The summable representative
    of 4.3.2(5), pp. 438–439, and 2.3.2(1), p. 73, give
    measurability of the joint integrality condition. *)
Lemma slice_integral_induction_step (T : C (k+m)) (hTK : FlatK (k+m) T)
    (hT : Flat (k+m) T) (A : X n -> C (k+v)) :
  measure_almost_everywhere prod [set p | exists hA : Flat (k+v) (A p.1),
    Slice v k g hg (A p.1) hA p.2 = Slice m k f hf T hT (join p)] ->
  measure_almost_everywhere (Leb n) [set y | Int (k+v) (A y)] ->
  (forall (B : C (k+v)) (hB : Flat (k+v) B), Int (k+v) B ->
    measure_almost_everywhere (Leb v) [set z | Int k (Slice v k g hg B hB z)]) ->
  measure_almost_everywhere (Leb m) [set y | Int k (Slice m k f hf T hT y)].
Proof.
move=> hIter hFirst hSecond.
have [G [hG hMeas _ _]] := @federer_4_3_2_5 R h2 N m k Full hFull K
  f hf L hLeast T hTK hT hRet.
pose D := [set z : FT | Int k (inc z)].
have hD : borel_set D := @slice_integral_class_borel R h2 N k K hRet.
pose P := [set y : X m | Int k (inc (G y))].
have hP : measure_measurable (Leb m) P.
  have h := @measurable_function_borel_preimage R (XT m) FT (Leb m)
    (hLeb m) (partial_function_total G) hMeas D hD.
  by rewrite partial_function_total_preimage in h.
pose Q := [set p : X n * X v | forall hA : Flat (k+v) (A p.1),
  Int k (Slice v k g hg (A p.1) hA p.2)].
have hQ : measure_almost_everywhere (Leb n)
    [set y | measure_almost_everywhere (Leb v) (product_vertical_section Q y)].
  apply: (measure_almost_everywhere_mono (hLeb n) _ hFirst)=> y hy.
  have hR := integral_current_is_rectifiable_supported hy.
  have hA : Flat (k+v) (A y) := ex_intro _ K (rectifiable_current_flat_supported hR).
  apply: (measure_almost_everywhere_mono (hLeb v) _ (hSecond (A y) hA hy))=> z hz hA'.
  by rewrite (Prop_irrelevance hA' hA).
have hGPair := (measure_bijection_almost_everywhere_iff
  (measure_bijection_inverse (euclidean_block_measure_bijection R n v)) _).2 hG.
have hImp : measure_almost_everywhere prod [set p | Q p -> P (join p)].
  apply: (measure_almost_everywhere_mono hp _
    (measure_almost_everywhere_and hp hIter hGPair))=> p [[hA he] hGp] hQp.
  change (inc (G (join p)) = Slice m k f hf T hT (join p)) in hGp.
  change (Int k (inc (G (join p)))).
  rewrite hGp -he.
  exact: hQp hA.
have hPae := @slice_integral_fubini R n v P Q hP hImp hQ.
apply: (measure_almost_everywhere_mono (hLeb m) _
  (measure_almost_everywhere_and (hLeb m) hPae hG))=> w [hw hGw].
change (inc (G w) = Slice m k f hf T hT w) in hGw.
change (Int k (Slice m k f hf T hT w)).
by rewrite -hGw.
Qed.
End SliceIntegralInductionStep.
