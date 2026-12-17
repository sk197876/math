(** Federer (1969), 4.1.28(3), p. 385, and 4.1.8,
    pp. 360–362. The Cartesian product of two compact
    rectifiable currents is rectifiable. This supplies
    the integer assertion of 4.3.20, p. 463. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCartesianMap
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanCompactLebesgueData
  SmoothCompactSet LipschitzUP LipschitzBasic
  CurrentSpaces CurrentEvaluation CurrentDomainTransport CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentCartesianDomain CurrentAmbientCartesianProduct CurrentAmbientLeftPointProduct
  CurrentAmbientRightPointProduct CurrentAmbientProductFiniteSums
  CurrentCartesianCompact CurrentCartesianEuclideanCharacteristic EuclideanCharacteristicDomainTransport
  OpenEuclideanCharacteristicCurrent OpenEuclideanCharacteristicFull
  CurrentOpenRestrictionIdentity CurrentCartesianFiniteMassBound
  CurrentAmbientProductLipschitzImage CurrentMassSealed CurrentMassBasic CurrentFiniteMassRepresentation
  CurrentFiniteMassLinearBound FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation RectifiableSingleUnsignedChart
  AdmissibleDeformationRectifiableRestriction AdmissibleDeformationIntervalProductRectifiable
  UnsignedCurrentChartUP UnsignedChartAmbientOmega EuclideanCompactCharacteristicField EuclideanCharacteristicCurrent
  CurrentBoundedCharacteristicFlat CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CompactSummableFullCurrentAction
  NormRegularity MapSliceSmoothLimit CurrentProperSupport CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentFlatSmoothPushforward CurrentFlatLipschitzPushforwardSealed
  CurrentPushforwardSealed
  CurrentJoinAffineSourcePushforward RectifiableCurrentPushforward CurrentLipschitzLebesgueActionDensity
  IntegralCurrentUnionGroups TopologicalGroupUP RectifiableIntegerScale VitaliNonmeasurableSet
  NuRepresentativeZeroPoints NuRepresentativeZeroDecomposition CurrentDirac
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureIntegralUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientRectifiableProduct.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hN i)).
Local Notation I i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i p := (@current_space R h2 i (Full i) (hFull i) p).
Local Notation K i := (smooth_compact_set (hN i) (Full i)).
Local Notation carrier := smooth_compact_carrier.
Local Notation Prod i j p q := (@current_ambient_cartesian_product R h2 i j p q).
Local Notation Rect i p := (@is_rectifiable_current R h2 i (Full i) (hFull i) p).
Local Notation Flat i p := (@is_flat_current R h2 i p (Full i) (hFull i)).
Local Notation mval i p := (@CurrentMass.value R h2 i p (Full i) (hFull i)).
Local Notation Leb i := (@euclidean_lebesgue_measure R i).
Local Notation MSet i A := (measure_measurable (Leb i) (carrier A)).
Local Notation Cell i A hA := (@euclidean_characteristic_current R h2 i (carrier A) hA).
Local Notation CellFlat i A hA := (@current_bounded_characteristic_flat R h2 i (carrier A) hA
  (@euclidean_smooth_compact_bounded R i (Full i) A)).
Local Notation Lip i j := (@is_metric_lipschitz R (M i) (M j) (Full i)).
Local Notation LLip i j f hf := (@metric_lipschitz_is_local R (M i) (M j) (Full i) f hf).
Local Notation Image i j p f hf S hS := (@CurrentFlatLipschitzPushforward.value R h2 i j p
  (Full i) (Full j) (hFull i) (hFull j) f (range i) hf S hS).
Local Notation Chart i p := (@is_unsigned_current_chart R h2 i p (Full i) (hFull i)).
Local Notation Field i := (@compact_summable_multivector_space R h2 i i (Full i) (hFull i)).
Local Notation FieldCurrent i := (@compact_summable_multivector_current R h2 i i (Full i) (hFull i)).
Local Notation FieldValue i := (@compact_summable_multivector_ambient_value R h2 i i (Full i) (hFull i)).
Local Notation Map i j k l := (@euclidean_cartesian_map R i j k l).

Local Lemma ambient_cartesian_characteristic i j (A : K i) (B : K j) (AB : K (i+j)%N)
    (hA : MSet i A) (hB : MSet j B) (hAB : MSet (i+j)%N AB)
    (e : carrier AB = @euclidean_cartesian_set R i j (carrier A) (carrier B)) :
  Prod i j i j (Cell i A hA) (Cell j B hB) = Cell (i+j)%N AB hAB.
Proof.
pose Domain := @euclidean_cartesian_set R i j (Full i) (Full j).
pose hDomain := @current_cartesian_domain_open R i j (Full i) (Full j) (hFull i) (hFull j).
pose L := @euclidean_cartesian_set R i j (carrier A) (carrier B).
have hL : measure_measurable (Leb (i+j)%N) L by rewrite /L -e.
rewrite /current_ambient_cartesian_product
  -(@open_euclidean_characteristic_current_full R h2 i (carrier A) hA)
  -(@open_euclidean_characteristic_current_full R h2 j (carrier B) hB).
rewrite (@current_cartesian_euclidean_characteristic R h2 i j
  (Full i) (Full j) (hFull i) (hFull j) (carrier A) (carrier B) hA hB hL).
rewrite (@euclidean_characteristic_domain_transport R h2 (i+j)%N Domain
  (Full (i+j)%N) hDomain (hFull (i+j)%N) (@current_cartesian_full_domain R i j) L hL).
have hSets := @open_euclidean_characteristic_set_equal R h2 (i+j)%N (Full (i+j)%N) (hFull (i+j)%N)
  L (carrier AB) hL hAB (esym e).
by rewrite hSets open_euclidean_characteristic_current_full.
Qed.

Local Lemma unsigned_chart_full_source n p (Q : C n p) :
  Chart n p Q ->
  exists (A : K p) (hA : MSet p A) (f : X p -> X n) (hf : Lip p n f),
    Image p n p f (LLip p n f hf) (Cell p A hA) (CellFlat p A hA) = Q.
Proof.
move=> hQ.
have [A [hA [xi [f [hf [hXi [_ hValue]]]]]]] :=
  @unsigned_current_chart_ambient_omega R h2 n p (Full n) (hFull n) Q hQ.
have [eta [hEta hCell]] := @euclidean_compact_characteristic_field_exists R h2 p (Full p) A hA.
have hEqFields : FieldValue p xi = FieldValue p eta.
  by apply: funext=> x; rewrite hXi hEta.
have eCell : FieldCurrent p xi = Cell p A hA.
  rewrite -hCell.
  apply: (@current_values_extensional R h2 p p (Full p) (hFull p))=> psi.
  have hI := @compact_summable_full_current_action R h2 p p xi psi.
  rewrite hEqFields in hI.
  exact: EFin_inj (measure_integral_unique hI (@compact_summable_full_current_action R h2 p p eta psi)).
rewrite current_open_restriction_identity in hValue.
exists A,hA,f,hf.
pose hFlatXi := @current_lipschitz_lebesgue_action_density_flat R h2 p p (Full p) (hFull p) xi.
rewrite -(@current_flat_lipschitz_pushforward_current_congruence R h2 p n p
  (Full p) (Full n) (hFull p) (hFull n) f (range p) (LLip p n f hf)
  (FieldCurrent p xi) (Cell p A hA) hFlatXi (CellFlat p A hA) eCell).
exact hValue.
Qed.

Local Lemma full_inner_lipschitz_equiv i j (f : X i -> X j) :
  Lip i j f <-> @is_metric_lipschitz R (I i) (I j) (Full i) f.
Proof.
have distanceE k (x y : X k) : @mdist R (I k) x y = @mdist R (M k) x y.
  rewrite inner_metric_normE real_norm_metric_distanceE.
  exact: (real_seminorm_subtract (hN k).1 y x).
split; move=> [L [hL [hL0 hBounds]]]; exists L; split=> //; split=> // x y hx hy;
  move: (hBounds x y hx hy); by rewrite !distanceE.
Qed.

(** Source for [current_ambient_product_unsigned_charts]:
    take the Cartesian product of the original compact
    parameter charts from Federer 4.1.28(3), p. 385. The
    characteristic identity follows from 4.1.8, pp. 360–362, and product
    Lipschitzness is as in 3.2.23, p. 260. *)
Lemma current_ambient_product_unsigned_charts m n p q (S : C m p) (T : C n q) :
  Chart m p S -> Chart n q T -> Chart (m+n)%N (p+q)%N (Prod m n p q S T).
Proof.
move=> hS hT.
have [A [hA [f [hf eS]]]] := unsigned_chart_full_source hS.
have [B [hB [g [hg eT]]]] := unsigned_chart_full_source hT.
pose AB := @Build_smooth_compact_set R (X (p+q)%N) (N (p+q)%N) (hN (p+q)%N) (Full (p+q)%N)
  (@euclidean_cartesian_set R p q (carrier A) (carrier B)) (fun _ _ => Logic.I)
  (@current_cartesian_compact R p q (carrier A) (carrier B)
    (smooth_compact_is_compact A) (smooth_compact_is_compact B)).
have hClosed : @closed (M (p+q)%N) (carrier AB).
  exact: compact_closed (@metric_hausdorff R (M (p+q)%N)) (smooth_compact_is_compact AB).
have hAB : MSet (p+q)%N AB.
  have h := @euclidean_distribution_measure_open R (p+q)%N (~` carrier AB) (closed_openC hClosed).
  by have h' := measure_measurable_complement h; rewrite setCK in h'.
pose F := Map p q m n f g.
have hF : Lip (p+q)%N (m+n)%N F.
  apply: (full_inner_lipschitz_equiv F).2.
  exact: (@euclidean_cartesian_map_lipschitz R p q m n f g
    ((full_inner_lipschitz_equiv f).1 hf) ((full_inner_lipschitz_equiv g).1 hg)).
have eP := @ambient_cartesian_characteristic p q A B AB hA hB hAB (erefl _).
have hP : Flat (p+q)%N (p+q)%N (Prod p q p q (Cell p A hA) (Cell q B hB)).
  by rewrite eP; exact: (CellFlat (p+q)%N AB hAB).
have h := @current_ambient_product_flat_lipschitz_image R h2 p q m n p q f g hf hg
  (LLip (p+q)%N (m+n)%N F hF) (Cell p A hA) (Cell q B hB)
  (CellFlat p A hA) (CellFlat q B hB) hP.
have hCon := @current_flat_lipschitz_pushforward_current_congruence R h2 (p+q)%N (m+n)%N (p+q)%N
  (Full (p+q)%N) (Full (m+n)%N) (hFull (p+q)%N) (hFull (m+n)%N)
  F (range (p+q)%N) (LLip (p+q)%N (m+n)%N F hF) _ _ hP (CellFlat (p+q)%N AB hAB) eP.
exists (Full (p+q)%N),(hFull (p+q)%N),AB,hAB,F,(range (p+q)%N),hF.
pose Source := @open_euclidean_characteristic_current R h2 (p+q)%N (Full (p+q)%N) (hFull (p+q)%N)
  (carrier AB) hAB.
have eSource : Source = Cell (p+q)%N AB hAB :=
  @open_euclidean_characteristic_current_full R h2 (p+q)%N (carrier AB) hAB.
have hSource : Flat (p+q)%N (p+q)%N Source by rewrite eSource; exact: (CellFlat (p+q)%N AB hAB).
exists hSource.
rewrite (@current_flat_lipschitz_pushforward_current_congruence R h2 (p+q)%N (m+n)%N (p+q)%N
  (Full (p+q)%N) (Full (m+n)%N) (hFull (p+q)%N) (hFull (m+n)%N)
  F (range (p+q)%N) (LLip (p+q)%N (m+n)%N F hF) Source _ hSource (CellFlat (p+q)%N AB hAB) eSource).
by rewrite -hCon h eS eT.
Qed.

Local Lemma current_ambient_product_mass_bound m n p q (S : C m p) (T : C n q) a b :
  (mval m p S <= a%:E)%E -> (mval n q T <= b%:E)%E ->
  (mval (m+n)%N (p+q)%N (Prod m n p q S T) <= (a*b)%:E)%E.
Proof.
move=> hS hT.
have hSF := le_lt_trans hS (ltry a); have hTF := le_lt_trans hT (ltry b).
have [a0 [ha0 eS]] := current_finite_mass_value hSF.
have [b0 [hb0 eT]] := current_finite_mass_value hTF.
have ha : a0 <= a by move: hS; rewrite eS lee_fin.
have hb : b0 <= b by move: hT; rewrite eT lee_fin.
pose A := @euclidean_cartesian_set R m n (Full m) (Full n).
pose hA := @current_cartesian_domain_open R m n (Full m) (Full n) (hFull m) (hFull n).
have hRaw := @current_cartesian_finite_mass_bound R h2 m n p q (Full m) (Full n)
  (hFull m) (hFull n) S T a0 b0 eS eT.
have hAB : ((a0*b0)%:E <= (a*b)%:E)%E.
  rewrite lee_fin; exact: ler_pM ha0 hb0 ha hb.
apply: le_trans _ hAB.
rewrite /current_ambient_cartesian_product.
have hCarried (B : set (X (m+n)%N)) (eB : A=B)
    (hB : forall x, B x -> norm_domain_interior (N (m+n)%N) B x)
    (D : @current_space R h2 (m+n)%N A hA (p+q)%N) :
  @CurrentMass.value R h2 (m+n)%N (p+q)%N B hB
    (@current_domain_transport R h2 (m+n)%N A hA B eB hB (p+q)%N D) =
  @CurrentMass.value R h2 (m+n)%N (p+q)%N A hA D.
  subst B; have eOpen : hB = hA := Prop_irrelevance _ _; subst hB.
  by rewrite current_domain_transport_refl.
by rewrite hCarried.
Qed.

Local Lemma rectifiable_unsigned_approximant n p (T : C n p) eps :
  (0 < p)%N -> Rect n p T -> 0 < eps ->
  exists Q : C n p, Chart n p Q /\ (mval n p (T-Q) < eps%:E)%E.
Proof.
move=> hp hR he.
have [Z [hZ [A [hA [f [hf [hLip [hFlat hError]]]]]]]] :=
  @rectifiable_current_single_unsigned_chart R h2 n p (Full n) (hFull n) hp T hR eps he.
pose S := @open_euclidean_characteristic_current R h2 p Z hZ (carrier A) hA.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 p n p Z (Full n) hZ (hFull n)
  f hf (@metric_lipschitz_is_local R (M p) (M n) Z f hLip) S hFlat.
exists Q; split; last exact hError.
by exists Z,hZ,A,hA,f,hf,hLip,hFlat.
Qed.

(** Source for [current_ambient_product_rectifiable_positive]:
    the positive-dimensional characterization 4.1.28(3),
    p. 385, is stable under products. Bilinearity of 4.1.8,
    p. 360, and its mass bound on p. 361 preserve the
    original mass approximation. *)
Theorem current_ambient_product_rectifiable_positive m n p q (S : C m p) (T : C n q) :
  (0<p)%N -> (0<q)%N -> Rect m p S -> Rect n q T ->
  Rect (m+n)%N (p+q)%N (Prod m n p q S T).
Proof.
move=> hp hq hS hT.
have hSC := rectifiable_current_compact_support hS.
have hTC := rectifiable_current_compact_support hT.
have hC := @current_ambient_cartesian_product_compact R h2 m n p q S T hSC hTC.
have hD : (0 < p+q)%N by rewrite addn_gt0 hp.
apply: (@federer_4_1_28 R h2 (m+n)%N (p+q)%N (Full (m+n)%N) (hFull (m+n)%N)
  (Prod m n p q S T) hC hD).2.1.2=> eps he.
have hSF := (rectifiable_current_is_flat_finite_mass hS).2.
have hTF := (rectifiable_current_is_flat_finite_mass hT).2.
have [a [ha eA]] := current_finite_mass_value hSF.
have [b [hb eB]] := current_finite_mass_value hTF.
pose B := a+b+1.
have hB : 0 < B by rewrite /B; lra.
have he2 : 0 < eps/2 by rewrite divr_gt0 // ltr0n.
pose delta := Num.min 1 (eps/2/B).
have hd : 0<delta by rewrite /delta lt_min ltr01 divr_gt0.
have hd1 : delta<=1 by rewrite /delta ge_min lexx.
have hdB : delta<=eps/2/B by rewrite /delta ge_min lexx orbT.
have [S' [hS' eS']] := @rectifiable_unsigned_approximant m p S delta hp hS hd.
have [T' [hT' eT']] := @rectifiable_unsigned_approximant n q T delta hq hT hd.
have hMA : (mval m p S <= a%:E)%E by rewrite eA.
have hMB : (mval n q T <= b%:E)%E by rewrite eB.
have hB1 : (mval n q T' <= (b+delta)%:E)%E.
  have hs := @current_finite_mass_linear_bound R h2 n q (Full n) (hFull n)
    (-1) (T-T') T delta b (ltW eT') hMB.
  by rewrite scaleN1r opprB subrK normrN normr1 mul1r addrC in hs.
have A1 := @current_ambient_product_mass_bound m n p q S (T-T') a delta hMA (ltW eT').
have A2 := @current_ambient_product_mass_bound m n p q (S-S') T' delta (b+delta) (ltW eS') hB1.
have eDiff : Prod m n p q S T-Prod m n p q S' T' =
    Prod m n p q S (T-T')+Prod m n p q (S-S') T'.
  have hBil := @current_ambient_cartesian_product_bilinear R h2 m n p q.
  by rewrite (bilBr hBil) (bilBl hBil) addrA subrK.
have hMain := @current_finite_mass_linear_bound R h2 (m+n)%N (p+q)%N (Full (m+n)%N) (hFull (m+n)%N)
  1 (Prod m n p q S (T-T')) (Prod m n p q (S-S') T') (a*delta) (delta*(b+delta)) A1 A2.
rewrite scale1r normr1 mul1r -eDiff in hMain.
have hBudget : a*delta + delta*(b+delta) <= eps/2.
  rewrite [a*delta]mulrC -mulrDr addrA.
  have hInside : a+b+delta <= B by rewrite /B lerD2l.
  apply: le_trans (ler_wpM2l (ltW hd) hInside) _.
  change (is_true (delta * B <= eps/2)).
  have hh := ler_wpM2r (ltW hB) hdB.
  by rewrite divfK ?gt_eqF in hh.
have hSmall : (mval (m+n)%N (p+q)%N (Prod m n p q S T-Prod m n p q S' T') < eps%:E)%E.
  apply: le_lt_trans hMain _.
  rewrite lte_fin; lra.
have [Z [hZ [A [hA [F [hImage [hLip [hFlat hValue]]]]]]]] :=
  @current_ambient_product_unsigned_charts m n p q S' T' hS' hT'.
exists Z,hZ,A,hA,F,hImage,hLip,hFlat.
by rewrite hValue.
Qed.

Local Lemma ambient_smooth_rectifiable_image m n p (f : X m -> X n)
    (hf : norm_class_all_orders (hN m) (hN n) (Full m) f) (S : C m p)
    (hS : @compact (M m) (@current_support R h2 m (Full m) (hFull m) p S)) :
  Rect m p S -> Rect n p (@current_compact_map_pushforward R h2 m n
    (Full m) (Full n) (hFull m) (hFull n) f (range m) hf p S hS).
Proof.
move=> hR.
pose hFlat := (rectifiable_current_is_flat_finite_mass hR).1.
pose hLocal := @map_slice_smooth_local_lipschitz R m n (Full m) f hf.
pose hp := @current_compact_map_proper R h2 m n p (Full m) (Full n) (hFull m)
  S f (range m) (norm_class_continuous (hf 0%N)) hS.
have e := @current_flat_lipschitz_pushforward_smooth R h2 m n p
  (Full m) (Full n) (hFull m) (hFull n) f (range m) hLocal S hFlat hf hp.
rewrite /current_compact_map_pushforward -e.
have [A hA] := hR.
eexists.
exact: (@rectifiable_current_lipschitz_pushforward R h2 m n p (Full m) (Full n)
  (hFull m) (hFull n) f (range m) hLocal A S hFlat hA).
Qed.

Local Lemma ambient_rectifiable_transport i p q (e : p=q) (S : C i p) :
  Rect i p S <-> Rect i q (@current_degree_transport R h2 i (Full i) (hFull i) p q e S).
Proof. by case: q /e; rewrite current_degree_transport_identity. Qed.

Local Lemma ambient_rectifiable_integer_combination m p (J : finType)
    (Q : J -> C m p) (a : J -> int) :
  (forall j, Rect m p (Q j)) -> Rect m p (\sum_j (a j)%:~R *: Q j).
Proof.
move=> hQ.
have hG := @rectifiable_current_union_subgroup R h2 m p (Full m) (hFull m).
apply: (big_ind (Rect m p)).
- exact: subgroup_unit hG.
- exact: subgroup_mul hG.
move=> j _.
have [A hA] := hQ j.
exists A.
apply: (@rectifiable_current_integer_scale R h2 m p (Full m) (hFull m) A (Q j) (a j)%:~R _ hA).
by exists (a j).
Qed.

(** Source for [current_ambient_product_rectifiable_left_zero]:
    in degree zero use the finite signed point sum of Federer
    4.1.24, pp. 380–381. The point-product image law of 4.1.8,
    p. 362, preserves rectifiability by 4.1.24, p. 380. *)
Lemma current_ambient_product_rectifiable_left_zero m n q (S : C m 0%N) (T : C n q) :
  Rect m 0%N S -> Rect n q T -> Rect (m+n)%N (0+q)%N (Prod m n 0%N q S T).
Proof.
move=> hS hT.
have [A [F [z [_ eS]]]] := @nu_rectifiable_zero_point_coefficients R h2 m
  (Full m) (hFull m) S hS.
have hTC := rectifiable_current_compact_support hT.
rewrite eS /nu_zero_point_sum current_ambient_product_first_weighted_sum.
apply: ambient_rectifiable_integer_combination=> a.
rewrite (@current_ambient_left_point_product R h2 m n (val a) q T hTC) /current_join_affine_current.
exact: ambient_smooth_rectifiable_image hT.
Qed.

(** Source for [current_ambient_product_rectifiable_right_zero]:
    the right point inclusion in Federer 4.1.8, p. 362,
    has the same rectifiable image property, by 4.1.24, p. 380. *)
Lemma current_ambient_product_rectifiable_right_zero m n p (S : C m p) (T : C n 0%N) :
  Rect m p S -> Rect n 0%N T -> Rect (m+n)%N (p+0)%N (Prod m n p 0%N S T).
Proof.
move=> hS hT.
have [A [F [z [_ eT]]]] := @nu_rectifiable_zero_point_coefficients R h2 n
  (Full n) (hFull n) T hT.
have hSC := rectifiable_current_compact_support hS.
rewrite eT /nu_zero_point_sum current_ambient_product_second_weighted_sum.
apply: ambient_rectifiable_integer_combination=> b.
apply: ((@ambient_rectifiable_transport (m+n)%N (p+0)%N p (addn0 p) _).2).
rewrite (@current_ambient_right_point_product R h2 m n (val b) p S hSC) /current_join_affine_current.
exact: ambient_smooth_rectifiable_image hS.
Qed.

(** Source for [current_ambient_product_rectifiable]: the
    rectifiability of the original compact product used for
    the integer index in Federer 4.3.20, p. 463. *)
Theorem current_ambient_product_rectifiable m n p q (S : C m p) (T : C n q) :
  Rect m p S -> Rect n q T -> Rect (m+n)%N (p+q)%N (Prod m n p q S T).
Proof.
case: p q S T=> [|p] [|q] S T.
- exact: current_ambient_product_rectifiable_left_zero.
- exact: current_ambient_product_rectifiable_left_zero.
- exact: current_ambient_product_rectifiable_right_zero.
exact: (@current_ambient_product_rectifiable_positive m n p.+1 q.+1 S T (ltn0Sn p) (ltn0Sn q)).
Qed.
End CurrentAmbientRectifiableProduct.
