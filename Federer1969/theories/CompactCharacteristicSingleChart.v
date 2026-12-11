(** Federer (1969), 4.1.29, p. 386, compact-subset example:
    E^m restricted to an original compact K has mass L^m(K),
    is compactly supported and is its own identity-chart image.
    The last fact supplies precisely condition (3) of 4.1.28;
    no positive-measure empty-interior example is constructed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  LipschitzUP LipschitzBasic CoveringFamilyUP
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed CurrentMassFiniteAlgebra
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicFull EuclideanLebesgueDimensions
  MeasureUP MeasureBasic CompactSummableMultivectorDensity
  FlatCurrentsUP CurrentBoundedCharacteristicCurrent CurrentBoundedCharacteristicFlat
  CurrentCharacteristicSupportClosure CurrentFlatLipschitzPushforwardSealed
  CurrentFlatIdentityPushforward RectifiableCurrentCharacterisationUP
  EuclideanCompactLebesgueData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCharacteristicChart.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation MX := (real_norm_metric_space hN).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Variable K : smooth_compact_set hN Full.
Variable hK : measure_measurable (@euclidean_lebesgue_measure R m)
  (smooth_compact_carrier K).
Local Notation T := (@euclidean_characteristic_current R h2 m
  (smooth_compact_carrier K) hK).
Local Notation M := (@CurrentMass.value R h2 m m Full hFull).

(** Source for [compact_characteristic_current_exact_mass]:
    the actual current E^m restricted to compact K has
    exactly mass L^m(K), as used for the nonzero current
    in 4.1.29, p. 386. The equality includes empty K
    and dimension zero; it follows from the original
    compact-summable field, without a normality premise. *)
Theorem compact_characteristic_current_exact_mass :
  M T = (@euclidean_lebesgue_measure R m) (smooth_compact_carrier K).
Proof.
have hBound := @euclidean_smooth_compact_bounded R m Full K.
have [xi [_ [hCurrent hSize]]] := @current_bounded_characteristic_current_exists
  R h2 m (smooth_compact_carrier K) hK hBound.
have hNumber : (@euclidean_lebesgue_measure R m) (smooth_compact_carrier K)
    \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative
    (euclidean_lebesgue_is_measure R m) (smooth_compact_carrier K))).
  exact: (@euclidean_smooth_compact_lebesgue_finite R m Full K).
rewrite -hCurrent (@compact_summable_multivector_current_mass
  R h2 m m Full hFull xi) hSize.
by rewrite fineK.
Qed.

(** Source for [compact_characteristic_current_support_bound]:
    the compact-subset current of 4.1.29, p. 386,
    is supported in its original K. Compactness turns
    the preceding closure support bound into this exact
    original index; no interior-point assumption is made. *)
Theorem compact_characteristic_current_support_bound :
  @current_support R h2 m Full hFull m T `<=` smooth_compact_carrier K.
Proof.
have hClosed : @closed MX (smooth_compact_carrier K).
  exact: (@compact_closed MX (smooth_compact_carrier K)
    (@metric_hausdorff R MX) (smooth_compact_is_compact K)).
have hSupport := @euclidean_characteristic_current_support_closure
  R h2 m (smooth_compact_carrier K) hK.
by rewrite -((@closure_id MX (smooth_compact_carrier K)).1 hClosed) in hSupport.
Qed.

(** Source for [compact_characteristic_current_compact_support]:
    E^m restricted to K is an actual compactly supported
    current, the compact-support premise used by the
    characterization in the example of 4.1.29, p. 386. *)
Theorem compact_characteristic_current_compact_support :
  @compact MX [set x | @current_support R h2 m Full hFull m T x].
Proof.
exact: (@current_support_compact_bound R h2 m m Full hFull K T
  compact_characteristic_current_support_bound).
Qed.

(** Source for [compact_characteristic_current_nonzero]:
    0 is unequal to E^m restricted to K when L^m(K)>0,
    the explicit first assertion of the compact-subset
    example in 4.1.29, p. 386. Only the printed
    conditional positive-measure hypothesis is retained. *)
Theorem compact_characteristic_current_nonzero :
  (0 < (@euclidean_lebesgue_measure R m) (smooth_compact_carrier K))%E -> T <> 0.
Proof.
move=> hPositive hZero.
have hMass := compact_characteristic_current_exact_mass.
rewrite hZero (@current_mass_zero R h2 m m Full hFull) in hMass.
by rewrite -hMass ltxx in hPositive.
Qed.

(** Source for [compact_characteristic_current_single_chart]:
    the identity map gives the literal single unsigned
    compact chart in condition (3) of 4.1.28, p. 385,
    used for E^1 restricted to K in 4.1.29, p. 386.
    The approximation error is zero at every positive
    tolerance. The flatness needed to type the old
    actual image is derived from the original density. *)
Theorem compact_characteristic_current_single_chart :
  @is_single_chart_mass_approximable_current R h2 m m Full hFull T.
Proof.
move=> epsilon hEpsilon.
have hImage : forall x : X, Full x -> Full x by move=> x hx; exact: hx.
have hLip : @is_metric_lipschitz R MX MX Full (fun x => x).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  by move=> x y hx hy; rewrite mul1r.
pose A := @open_euclidean_characteristic_current R h2 m Full hFull
  (smooth_compact_carrier K) hK.
have hA : A = T.
  exact: (@open_euclidean_characteristic_current_full R h2 m
    (smooth_compact_carrier K) hK).
have hFlat : @is_flat_current R h2 m m Full hFull A.
  rewrite hA; exact: (@current_bounded_characteristic_flat R h2 m
    (smooth_compact_carrier K) hK (@euclidean_smooth_compact_bounded R m Full K)).
exists Full, hFull, K, hK, (fun x : X => x), hImage, hLip, hFlat.
have hIdentity := @current_flat_lipschitz_identity_pushforward R h2 m m
  Full hFull hImage (@metric_lipschitz_is_local R MX MX Full (fun x => x) hLip)
  A hFlat.
rewrite hIdentity hA subrr (@current_mass_zero R h2 m m Full hFull).
by rewrite lte_fin.
Qed.
End CompactCharacteristicChart.
