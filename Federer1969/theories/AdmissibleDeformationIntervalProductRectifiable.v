(** Federer (1969), 4.1.24, pp. 380-381, with 4.1.8, pp. 360-362,
    4.1.14, pp. 370-372, and 4.1.28, pp. 384-386: if Q is a rectifiable
    current on an open W in R^n, then the Cartesian product [0,1] x Q
    of the oriented time segment with Q is rectifiable on A x W.  In
    positive degree p use condition (3) of 4.1.28: Q is approximated in
    mass by f#(E^p restricted to A0) for a compact A0 and a Lipschitz
    f.  Then [0,1] x f#(E^p restricted to A0) equals
    (1 x f)#(E^(1+p) restricted to [0,1] x A0), and
    M([0,1] x X) <= M(X), so [0,1] x Q satisfies (3) of 4.1.28.  The
    degree zero case is AdmissibleDeformationTimeProductZero.v.  This
    discharges [current_time_product_rectifiable_law], used for the
    rectifiability of H_u(f,g)T in Federer 4.2.2, p. 398. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCartesianMap EuclideanBlockCoordinates
  LipschitzUP LipschitzBasic SmoothCompactSet CurrentSpaces
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion FlatCurrentsUP
  CurrentFiniteMassRepresentation CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianProductBilinear
  CurrentCartesianMassBound CurrentHomotopyUP CurrentHomotopyDomain
  CurrentHomotopyTimeSegment CurrentCompactTimeCylinder
  CurrentFlatTimeCylinder OrientedSegmentCurrentSealed OrientedSegmentMass
  EuclideanOneCoordinate OpenEuclideanCharacteristicCurrent MeasureUP
  EuclideanLebesgueDimensions
  EuclideanCompactCharacteristicField CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  AdmissibleDeformationTimeSegmentCharacteristic
  AdmissibleDeformationTimeProductZero
  AdmissibleDeformationTimeProductMap
  AdmissibleDeformationTimeProductPushforward
  AdmissibleDeformationChainRectifiableReduction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationIntervalProductRectifiable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable A : set R.
Hypothesis hA : @is_homotopy_parameter_interval R A.
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation S0 := (@current_homotopy_time_segment R A hA h2).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1%N)).

(** Source for [current_homotopy_time_segment_unit_mass]: the oriented
    segment [0,1] has mass 1, Federer 4.1.8, p. 362. *)
Lemma current_homotopy_time_segment_unit_mass :
  @CurrentMass.value R h2 1%N 1%N AT hAT S0 = 1%E.
Proof.
rewrite /current_homotopy_time_segment oriented_segment_current_mass.
congr (_%:E); apply: inner_norm_value; first exact: ler01.
rewrite /euclidean_inner_product big_ord1 /euclidean_one_embed !ffunE.
by rewrite subr0 mulr1 expr1n.
Qed.


(** Source for [current_flat_lipschitz_pushforward_current_congruence]:
    the flat Lipschitz image f#T of 4.1.14, p. 371, depends only on T,
    not on the evidence of flatness. *)
Lemma current_flat_lipschitz_pushforward_current_congruence d nu p
    (Z : set (R_n R d)) (V : set (R_n R nu))
    (hZ : forall x, Z x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R d)) Z x)
    (hV : forall y, V y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R nu)) V y)
    (f : R_n R d -> R_n R nu) (hImage : forall x, Z x -> V (f x))
    hLocal (T1 T2 : @current_space R h2 d Z hZ p)
    (h1 : @is_flat_current R h2 d p Z hZ T1)
    (h2' : @is_flat_current R h2 d p Z hZ T2) :
  T1 = T2 ->
  @CurrentFlatLipschitzPushforward.value R h2 d nu p Z V hZ hV f hImage
    hLocal T1 h1 =
  @CurrentFlatLipschitzPushforward.value R h2 d nu p Z V hZ hV f hImage
    hLocal T2 h2'.
Proof. by move=> e; subst T2; rewrite (Prop_irrelevance h1 h2'). Qed.

Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation AW := (@current_homotopy_product_domain R n A W).
Local Notation hAW := (@current_cartesian_domain_open R 1%N n AT W hAT hW).
Local Notation Prod p := (@CartesianCurrentProduct.value R h2 1%N n 1%N p
  AT W hAT hW S0).
Local Notation M p := (@CurrentMass.value R h2 n p W hW).

(** Source for [current_homotopy_time_product_mass]: M([0,1] x T) <=
    M(T), Federer 4.1.8, p. 361, since M([0,1]) = 1. *)
Lemma current_homotopy_time_product_mass p (T : @current_space R h2 n W hW p) :
  (M p T < +oo)%E ->
  (@CurrentMass.value R h2 (1 + n)%N (1 + p)%N AW hAW (Prod p T) <=
    M p T)%E.
Proof.
move=> hT.
have hS0 : (@CurrentMass.value R h2 1%N 1%N AT hAT S0 < +oo)%E.
  by rewrite current_homotopy_time_segment_unit_mass ltey.
have hRepS := @current_finite_mass_representation R h2 1%N 1%N AT hAT S0 hS0.
have hRepT := @current_finite_mass_representation R h2 n p W hW T hT.
have hT0 := @current_mass_nonnegative R h2 n p W hW T.
have hDef : mule_def (@CurrentMass.value R h2 1%N 1%N AT hAT S0) (M p T).
  rewrite current_homotopy_time_segment_unit_mass.
  by apply: mule_def_fin; rewrite // ge0_fin_numE.
have hBound := @current_cartesian_mass_bound R h2 1%N n 1%N p AT W hAT hW
  S0 T hRepS hRepT hDef.
by rewrite current_homotopy_time_segment_unit_mass mul1e in hBound.
Qed.

(** Source for [current_homotopy_time_product_positive_rectifiable]: if
    Q in R_p(W) with p > 0, then [0,1] x Q in R_(1+p)(A x W), Federer
    4.1.24, p. 380, by condition (3) of 4.1.28, p. 385, the identity
    [0,1] x f#E = (1 x f)#([0,1] x E) of 4.1.14, p. 371, and
    [0,1] x (E^p restricted to A0) = E^(1+p) restricted to
    [0,1] x A0, 4.1.8, p. 362. *)
Theorem current_homotopy_time_product_positive_rectifiable p
    (Q : @current_space R h2 n W hW p) :
  (0 < p)%N ->
  @is_rectifiable_current R h2 n W hW p Q ->
  @is_rectifiable_current R h2 (1 + n)%N AW hAW (1 + p)%N (Prod p Q).
Proof.
move=> hp hQ; have [K hK] := hQ.
have hFlatQ := @rectifiable_current_flat_supported R h2 n p W hW K Q hK.
have hCompactQ := @flat_supported_current_compact R h2 n p W hW K Q hFlatQ.
have hFlatP := @flat_current_time_cylinder R h2 n p A W hA hW K Q hFlatQ.
have hCompactP := @flat_supported_current_compact R h2 (1 + n)%N (1 + p)%N
  AW hAW _ _ hFlatP.
have h3 := (@federer_4_1_28 R h2 n p W hW Q hCompactQ hp).2.1.1 hQ.
have hp1 : (0 < 1 + p)%N by rewrite add1n.
apply: (@federer_4_1_28 R h2 (1 + n)%N (1 + p)%N AW hAW (Prod p Q)
  hCompactP hp1).2.1.2 => e he.
have [Z0 [hZ0 [A0 [hA0 [f [hImage [hLip [hFlatE hM]]]]]]]] := h3 e he.
pose Z1 := @current_homotopy_product_domain R p A Z0.
pose hZ1 := @current_cartesian_domain_open R 1%N p AT Z0 hAT hZ0.
pose A1 := @current_compact_time_cylinder R p A Z0 hA A0.
have hA1 : measure_measurable (@euclidean_lebesgue_measure R (1 + p))
    (smooth_compact_carrier A1).
  exact: (@current_homotopy_unit_band_cartesian_measurable R p _ hA0).
pose F := @euclidean_cartesian_map R 1%N p 1%N n
  (fun t : R_n R 1%N => t) f.
have hImageF := @current_time_product_map_image R p n A Z0 W f hImage.
have [L [hL hLb]] := hLip.
have hLipF : @is_metric_lipschitz R
    (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R (1 + p))))
    (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R (1 + n))))
    Z1 F.
  exists (L + 1); split; first by rewrite addr_gt0.
  apply: euclidean_cartesian_map_lipschitz_bound.
    split; first by rewrite addr_ge0 // ltW.
    move=> x y _ _; rewrite -[X in X <= _]mul1r ler_wpM2r ?mdist_ge0 //.
    by rewrite lerDr ltW.
  apply: (LipschitzBasic.metric_lipschitz_bound_increase hLb).
  by rewrite lerDl.
have hFlatF := @euclidean_compact_characteristic_open_flat R h2 (1 + p)%N
  Z1 hZ1 A1 hA1.
exists Z1, hZ1, A1, hA1, F, hImageF, hLipF, hFlatF.
pose E0 := @open_euclidean_characteristic_current R h2 p Z0 hZ0
  (smooth_compact_carrier A0) hA0.
pose P0 := @CartesianCurrentProduct.value R h2 1%N p 1%N p AT Z0 hAT hZ0
  S0 E0.
have hE : @open_euclidean_characteristic_current R h2 (1 + p)%N Z1 hZ1
    (smooth_compact_carrier A1) hA1 = P0.
  rewrite /P0 (@current_homotopy_time_segment_characteristic_product R h2 A
    hA p Z0 hZ0 _ hA0).
  exact: f_equal (Prop_irrelevance _ _).
have hFlat0 := @current_time_product_flat R h2 p p A hA Z0 hZ0 E0 hFlatE.
rewrite (current_flat_lipschitz_pushforward_current_congruence hAW
  hImageF (metric_lipschitz_is_local hLipF) hFlatF hFlat0 hE).
rewrite -(@current_time_product_lipschitz_pushforward R h2 A hA p n p Z0 W
  hZ0 hW f hImage (metric_lipschitz_is_local hLip) E0 hFlatE).
set Y := CurrentFlatLipschitzPushforward.value _ _ _ _ _ _ _ _ _ _ _ _ _ _.
have hLin := @current_cartesian_product_second_linear R h2 1%N n 1%N p
  AT W hAT hW S0 (-1) Y Q.
rewrite !scaleN1r in hLin.
rewrite addrC -hLin addrC.
have hFin := lt_trans hM (ltry e).
exact: le_lt_trans (current_homotopy_time_product_mass hFin) hM.
Qed.

End AdmissibleDeformationIntervalProductRectifiable.

(** Source for [current_time_product_rectifiable_law_holds]: [0,1] x Q
    is rectifiable for every rectifiable Q on an open W, Federer 4.1.24,
    pp. 380-381, with 4.1.8, 4.1.14 and 4.1.28; this is the fact used
    without comment in 4.2.2, p. 398, for the rectifiability of
    H_u(f,g)T. *)
Theorem current_time_product_rectifiable_law_holds (R : realType)
    (h2 : (1 + 1 : R) != 0) n :
  current_time_product_rectifiable_law h2 n.
Proof.
move=> A hA W hW [|p] Q hQ.
  exact: (@current_homotopy_time_product_zero_rectifiable R h2 A hA n W hW
    Q hQ).
exact: (@current_homotopy_time_product_positive_rectifiable R h2 A hA n W hW
  p.+1 Q (ltn0Sn p) hQ).
Qed.
