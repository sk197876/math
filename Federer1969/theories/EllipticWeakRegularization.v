(** Federer (1969), 5.2.3, p. 536: the original weak
    identity for smooth tests extends to compact class-one
    tests by regularization using 4.1.2 and 4.1.14. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions HomSpaceNormTopology InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness NormMetric NormClassOneUP NormClassZeroArithmetic NormRegularity
  NormCompactFunctionBound SmoothCompactSet CurrentMapDifferential TopologicalBorel
  SymmetricForms SymmetricOperatorNorm MeasureUP MeasureBasic MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension MeasurableZeroExtension
  EllipticL2 EllipticSystemForms EllipticWeakSystems EllipticClassOneWeakSystems
  EllipticClassOneTestApproximation EllipticClassOneTestSupport EllipticTestGradient
  EllipticCoefficientContinuity EllipticCompactCoefficientEnergy EllipticEnergySeqLimit
  EllipticCompactL2Norm EllipticCompactTestNorm EllipticRestrictedL2 EllipticWeakRestrictedData
  EllipticLocalMeasurability EllipticL2PairingBound EllipticPairingRegularization
  EllipticCompactPairingTransfer EllipticWeakTestLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularizeWeakEquation.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variable lambda M : R.
Variables (Omega : partial_function T TH) (chi : partial_function T TY).
Variable f : X -> Y.
Local Notation tY := (fun g : X -> Y => partial_function_total (fun x : T => (g x : TY))).
Local Notation tH := (fun g : X -> H => partial_function_total (fun x : T => (g x : TH))).
Local Notation tends := (fun (a : nat -> R) (b : R) =>
  forall e : R, 0<e -> exists N : nat, forall i, (N<=i)%N -> `|a i-b|<e).

(** Source for [elliptic_weak_system_class_one_regularization]:
    the first weak identity extends to tests of class one as
    stated in Federer 5.2.3, p. 536. The two sources retain
    their original partial domains throughout. *)
Theorem elliptic_weak_system_class_one_regularization :
  0<=M ->
  (forall x, U x -> (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  is_elliptic_weak_solution U A lambda Omega chi f ->
  is_elliptic_class_one_weak_equation U A lambda Omega chi f.
Proof.
move=> hM hBound hA [hf [hLpO [hLpX hWeak]]] theta K ht hOff.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
have [hOm [lOm [hOmN _]]] := @elliptic_lp2_hilbert_data R T H Q hH nu hn Omega hLpO.
have [hChi [lChi [hChiN _]]] := @elliptic_lp2_hilbert_data R T Y J hY nu hn chi hLpX.
have [C [g [hKC [hTests [hGOff hNear]]]]] := @elliptic_class_one_test_approximation R m k U theta K ht hOff.
pose L := smooth_compact_carrier C.
have hLU : L `<=` U := fun x => smooth_compact_in_domain C x.
have hLClosed := compact_closed (@metric_hausdorff R NT) (smooth_compact_is_compact C).
have hLMeas := @euclidean_distribution_measure_borel R m L (closed_borel_set hLClosed).
have hLR := measure_restrict_measurable S hLMeas.
have hLFinite := @euclidean_distribution_measure_compact_finite R m L (smooth_compact_is_compact C).
have hL0 := measure_nonnegative hm L.
have hLNum : mu L \is a fin_num by rewrite (ge0_fin_numE hL0).
pose mass := fine (mu L).
have hMass : mu L = mass%:E := esym (fineK hLNum).
have hMassR : nu L = mass%:E.
  by rewrite (@measure_restrict_subset_value R T mu S L hLU) hMass.
have hAE : measure_almost_everywhere nu S :=
  @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx=>hx).
have hTOff x : ~L x -> theta x=0.
  by move=> hx; exact (@hOff x (fun h=>hx (@hKC x h))).
have hg1 i := (hTests i).1 1%N.
have hTDOff x (hx : U x) (hKx : ~L x) : D theta x=0 :=
  @elliptic_class_one_test_gradient_zero R m k U C theta ht hTOff x hx hKx.
have hGDOff i x (hx : U x) (hKx : ~L x) : D (g i) x=0 :=
  @elliptic_class_one_test_gradient_zero R m k U C (g i) (hg1 i) (hGOff i) x hx hKx.
have hF0 := norm_class_continuous hf.
have hT0 := norm_class_continuous ht.
have hG0 i := norm_class_continuous (hg1 i).
have hDF0 := elliptic_gradient_hilbert_continuous hf.
have hDT0 := elliptic_gradient_hilbert_continuous ht.
have hDG0 i := elliptic_gradient_hilbert_continuous (hg1 i).
have [b0 hb0] := @elliptic_compact_coefficient_energy_exists R m k U C A (D f) (D theta)
  M hM hBound hA hDF0 hDT0 hTDOff.
have [hTM [p0 [hTP _]]] := @elliptic_compact_test_l2_finite R m Y J hY U C theta hT0
  (fun x _=>hTOff x).
have [hDTM [pD [hTD _]]] := @elliptic_compact_test_l2_finite R m H Q hH U C (D theta)
  hDT0 hTDOff.
have hFM := @elliptic_restricted_continuous_field_measurable R m Y J hY U S f
  (fun _ h=>h) hF0.
have [lF hlF] := @elliptic_continuous_field_compact_l2_finite R m Y J hY U L L f
  (smooth_compact_is_compact C) hLU (fun _ h=>h) hF0.
pose F := @partial_function_zero_extension T TY 0 L (tY f).
have hFM0 := @measurable_zero_extension R T TY nu hn 0 L (tY f) hLR hFM.
have hLF := @elliptic_l2_norm_zero_extension R T Y J hY nu hn L (tY f) hLR hFM.
rewrite (@elliptic_l2_nested_restriction R T Y J hY mu (tY f) S L hLU) hlF in hLF.
have [a0 [ha0 _]] := @elliptic_l2_pairing_bound R T Y J hY k
  (@coordinate_basis R k) (@coordinate_basisP R k) nu hn F (tY theta) lF p0 hFM0 hTM hLF hTP.
have [ell [basis hBasis]] := @hom_space_finite_basis R X Y m
  (@coordinate_basis R m) (@coordinate_basisP R m) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [p [hp _]] := @elliptic_l2_pairing_bound R T H Q hH ell basis hBasis
  nu hn Omega (tH (D theta)) lOm pD hOm hDTM hOmN hTD.
have [q [hq _]] := @elliptic_l2_pairing_bound R T Y J hY k
  (@coordinate_basis R k) (@coordinate_basisP R k) nu hn chi (tY theta) lChi p0 hChi hTM hChiN hTP.
have hSupp (g0 : X -> Y) (h0 : forall x, ~L x -> g0 x=0) :
    measure_almost_everywhere nu [set x | L x \/ g0 x=0].
  apply: (measure_almost_everywhere_mono hn _ hAE)=> x _.
  case: (pselect (L x))=> hx; [by left|by right; exact: h0].
have hPair g0 z (h0 : forall x, ~L x -> g0 x=0) :=
  @elliptic_pairing_with_compact_test R T Y J hY nu hn L f g0 z (hSupp g0 h0).
have hValues i : exists v : (R * R) * (R * R),
    is_elliptic_energy U A (D f) (D (g i)) v.1.1 /\
    elliptic_l2_pairing nu J F (tY (g i)) v.1.2%:E /\
    elliptic_l2_pairing nu Q Omega (tH (D (g i))) v.2.1%:E /\
    elliptic_l2_pairing nu J chi (tY (g i)) v.2.2%:E /\ v.1.1+lambda * v.1.2 = v.2.1+v.2.2.
  have [b [a [o [c [hb [ha [ho [hc he]]]]]]]] := hWeak (g i) (hTests i).
  exists ((b,a),(o,c)); split=> //; split=> //.
  exact: (hPair (g i) a (hGOff i)).1 ha.
have [vals hVals] := choice hValues.
pose bv i := (vals i).1.1.
pose av i := (vals i).1.2.
pose pv i := (vals i).2.1.
pose qv i := (vals i).2.2.
have [Fmax [hFmax hFD]] := @norm_class_zero_compact_bounded R X H NX NH GX GH U L (D f)
  (smooth_compact_is_compact C) hLU hDF0.
have [Tmax [hTmax hTDmax]] := @norm_class_zero_compact_bounded R X H NX NH GX GH U L (D theta)
  (smooth_compact_is_compact C) hLU hDT0.
have hBLim : tends bv b0.
  apply: (@elliptic_energy_compact_uniform_limit R T H NH GH S L mu hm hLMeas mass hMass A M
    hM hBound (fun _=>D f) (fun i=>D (g i)) (D f) (D theta) Fmax Tmax b0 bv
    (ltW hFmax) (ltW hTmax) _ _ hb0 (fun i=>(hVals i).1)).
  - by move=> x hx; split; [exact: hFD|exact: hTDmax].
  - move=> i x hx hK'; split; [exact: hGDOff i x hx hK'|exact: hTDOff x hx hK'].
  move=> eps he; have [d hd] := hNear eps he.
  exists d=> i hi x hx; split; last exact: (hd i hi x hx).2.
  by rewrite subrr inner_norm0.
have hOffY i : measure_almost_everywhere nu [set x | ~L x -> g i x = theta x].
  apply: (measure_almost_everywhere_mono hn _ hAE)=> x _ hx.
  by rewrite (hGOff i x hx) (hTOff x hx).
have hOffH i : measure_almost_everywhere nu [set x | ~L x -> D (g i) x = D theta x].
  apply: (measure_almost_everywhere_mono hn _ hAE)=> x hx hKx.
  by rewrite (hGDOff i x hx hKx) (hTDOff x hx hKx).
have hMY i := @elliptic_restricted_continuous_field_measurable R m Y J hY U S
  (fun x=>g i x-theta x) (fun _ h=>h) (norm_class_zero_subtract GY (hG0 i) hT0).
have hMH i := @elliptic_restricted_continuous_field_measurable R m H Q hH U S
  (fun x=>D (g i) x-D theta x) (fun _ h=>h) (norm_class_zero_subtract GH (hDG0 i) hDT0).
have hNearY (e : R) (he : 0<e) : exists n, forall i, (n<=i)%N -> forall x, L x -> NY (g i x-theta x)<e.
  have [n hn0] := hNear e he; by exists n=> i hi x hx; exact: (hn0 i hi x hx).1.
have hNearH (e : R) (he : 0<e) : exists n, forall i, (n<=i)%N -> forall x, L x -> NH (D (g i) x-D theta x)<e.
  have [n hn0] := hNear e he; by exists n=> i hi x hx; exact: (hn0 i hi x hx).2.
have hALim := @elliptic_pairing_compact_uniform_limit R T Y J hY nu hn F k
  (@coordinate_basis R k) (@coordinate_basisP R k) L mass lF hLR hMassR hFM0 hLF
  g theta av a0 ha0 (fun i=>(hVals i).2.1) hMY hOffY hNearY.
have hPLim := @elliptic_pairing_compact_uniform_limit R T H Q hH nu hn Omega ell basis hBasis
  L mass lOm hLR hMassR hOm hOmN (fun i=>D (g i)) (D theta) pv p hp
  (fun i=>(hVals i).2.2.1) hMH hOffH hNearH.
have hQLim := @elliptic_pairing_compact_uniform_limit R T Y J hY nu hn chi k
  (@coordinate_basis R k) (@coordinate_basisP R k) L mass lChi hLR hMassR hChi hChiN
  g theta qv q hq (fun i=>(hVals i).2.2.2.1) hMY hOffY hNearY.
have hId := @elliptic_regularized_weak_identity R bv av pv qv b0 a0 p q lambda
  hBLim hALim hPLim hQLim (fun i=>(hVals i).2.2.2.2).
exists b0,a0,p,q; split; first exact: hb0.
split; first exact: (hPair theta a0 hTOff).2 ha0.
split; first exact: hp.
split; [exact: hq|exact: hId].
Qed.
End RegularizeWeakEquation.
