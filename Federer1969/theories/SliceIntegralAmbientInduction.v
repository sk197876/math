(** Federer (1969), 4.3.6, p. 443: for the integral-current
    clause, split off the first coordinate in each positive
    dimensional induction step and use the exact iterated slice. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormFiniteLinearBound InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  SmoothCompactSet CurrentSpaces CurrentDegreeTransport
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions RectifiableCurrentBasic
  LipschitzUP LipschitzBasic LipschitzConstant LipschitzNeighbourhoodRetractUP
  MetricLipschitzComposition OpenLocalLipschitzCompact
  MeasureUP MeasureAlmostUP MeasureAlmostBasic ProductMeasure
  MapSliceDefinition MapSliceImage SliceIteratedLinearContraction
  SliceIteratedProduct SliceIntegralScalarEndpoint SliceIntegralInductionStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralAmbientInduction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable N : nat.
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
Local Notation Tr d e h := (@current_degree_transport R h2 N Full hFull d e h).
Local Notation Flat d := (@is_flat_current R h2 N d Full hFull).
Local Notation Int d := (@is_integral_current_supported_in R h2 N Full hFull d K).
Local Notation Slice d j f hf T hT := (@map_slice R h2 N d j Full hFull f hf T hT).
Local Notation Leb d := (@euclidean_lebesgue_measure R d).
Local Notation hLeb d := (euclidean_lebesgue_is_measure R d).

(** Source for [slice_integral_bounded_linear_lipschitz]: bounded linear
    coordinate maps obey the Lipschitz bound of Federer 2.2.7,
    pp. 63–64, for the induction in 4.3.6, p. 443. *)
Local Lemma slice_integral_bounded_linear_lipschitz a b (A : Hom (X a) (X b)) :
  @is_metric_lipschitz R (XT a) (XT b) setT A.
Proof.
have [c [hc hA]] := @norm_finite_linear_bounded R (X a) (X b)
  (NX a) (NX b) (hNX a) (hNX b) a (@coordinate_basis R a) (@coordinate_basisP R a) A.
apply: (@metric_lipschitz_of_bound R (XT a) (XT b) setT A c).
split; first exact: hc.
move=> x y _ _.
rewrite !real_norm_metric_distanceE -(linB (hom_linear A)).
exact: hA.
Qed.

(** Source for [slice_integral_ambient_statement]: the integral-current
    conclusion of Federer 4.3.6, p. 443, with a fixed compact retract
    in the ambient space for the dimension induction. *)
Definition slice_integral_ambient_statement n :=
  forall k (f : X N -> X n) (hf : @is_metric_lipschitz R (XT N) (XT n) Full f)
      (T : C (k+n)) (hT : Flat (k+n) T),
    Int (k+n) T -> measure_almost_everywhere (Leb n)
      [set y | Int k (Slice n k f (metric_lipschitz_is_local hf) T hT y)].

(** Source for [slice_integral_ambient_block_step]: the induction from
    the scalar and v-dimensional claims in Federer 4.3.6, p. 443,
    uses the slices by the two coordinate blocks in 4.3.5. *)
Local Lemma slice_integral_ambient_block_step v :
  slice_integral_ambient_statement v -> slice_integral_ambient_statement (1+v).
Proof.
move=> hV k f hf T hT hI.
pose p := @euclidean_first_block_map R 1 v.
pose q := @euclidean_last_block_map R 1 v.
pose F x := p (f x).
pose G x := q (f x).
have hF := metric_lipschitz_whole_composite hf (slice_integral_bounded_linear_lipschitz p).
have hG := metric_lipschitz_whole_composite hf (slice_integral_bounded_linear_lipschitz q).
pose hFL := metric_lipschitz_is_local hF.
pose hGL := metric_lipschitz_is_local hG.
pose hL := metric_lipschitz_is_local hf.
have hEq x : Full x -> f x = @euclidean_block_join R 1 v (F x, G x).
  move=> _; symmetry; exact: euclidean_block_splitK.
pose deg := @slice_iterated_degree 1 v k.
pose S := Tr _ _ (esym deg) T.
have hSI : Int (k+v+1) S.
  have hCast a b (h : a=b) (Q : C a) : Int a Q -> Int b (Tr a b h Q).
    by case: b /h.
  exact: (hCast _ _ (esym deg) T hI).
have hSK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hSI).
pose hS : Flat (k+v+1) S := ex_intro _ K hSK.
have hST : Tr _ _ deg S = T.
  have hCancel a b (h : a=b) (Q : C b) : Tr _ _ h (Tr _ _ (esym h) Q) = Q.
    by move: Q; case: b /h.
  exact: hCancel.
pose A y := Slice 1 (k+v) F hFL S hS y.
have hA := @slice_integral_ambient_scalar R h2 N (k+v) K hRet F hF S hS hSI.
have hIter := @federer_4_3_5 R h2 N 1 v k Full hFull K hRet
  F G f hFL hGL hL hEq S hSK.
have hIter' : measure_almost_everywhere (product_measure (hLeb 1%N) (hLeb v))
    [set yz | exists hA' : Flat (k+v) (A yz.1),
      Slice v k G hGL (A yz.1) hA' yz.2 = Slice (1+v) k f hL T hT (euclidean_block_join yz)].
  apply: (measure_almost_everywhere_mono (product_measure_is_measure (hLeb 1%N) (hLeb v))
    _ hIter)=> yz [hY hSlice].
  exists hY; rewrite hSlice.
  suff he : forall (B : C (k+(1+v))) (hB : Flat (k+(1+v)) B), B = T ->
      Slice (1+v) k f hL B hB (euclidean_block_join yz) =
      Slice (1+v) k f hL T hT (euclidean_block_join yz).
    exact: he _ _ hST.
  move=> B hB e; subst B.
  by rewrite (Prop_irrelevance hB hT).
pose hFK := @norm_open_local_lipschitz_compact R (X N) (X (1+v))
  (NX N) (NX (1+v)) (hNX N) (hNX (1+v)) Full f (smooth_compact_carrier K) hFull hL
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hTK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hI).
exact: (@slice_integral_induction_step R h2 N 1 v k K hRet G f hGL hL
  (metric_lipschitz_constant hFK) (metric_lipschitz_constant_specification hFK)
  T hTK hT A hIter' hA (hV k G hG)).
Qed.

(** Source for [slice_integral_ambient_positive]: the integral-current
    assertion of Federer 4.3.6, p. 443, in positive target dimension,
    by induction using 4.3.4, 4.2.16 and 4.3.5. *)
Lemma slice_integral_ambient_positive n : slice_integral_ambient_statement n.+1.
Proof.
elim: n=> [|n hN].
  move=> k f hf T hT.
  exact: (@slice_integral_ambient_scalar R h2 N k K hRet f hf T hT).
have hStep m : (1+n.+1=m)%N -> slice_integral_ambient_statement m.
  by move=> <-; exact: slice_integral_ambient_block_step hN.
exact: hStep _ (add1n n.+1).
Qed.
End SliceIntegralAmbientInduction.
