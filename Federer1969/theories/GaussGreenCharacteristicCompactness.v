(** Federer (1969), 4.5.6, pp. 478–479. The characteristic
    top currents are compact in mass on a fixed compact retract
    under a common normal-mass bound, by 4.2.17(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers SmoothCompactSet
  CurrentSpaces CurrentDensityUP CurrentMassSealed NormalCurrentsUP
  CurrentAboveDimension
  CurrentVariationSubadditive CurrentSliceFlatLength
  CurrentFlatNorm FlatCurrentsUP FlatCurrentFinite FlatCurrentClosure
  ModuleQuotient
  FlatCurrentMassNoFillings CurrentFlatSequenceLimitUP
  FlatCompactnessStatement FlatCompactnessTheorem
  LipschitzNeighbourhoodRetractUP EuclideanTopCurrentMass
  EuclideanLebesgueDimensions EuclideanCharacteristicCurrent
  CharacteristicCurrentDifferenceMass MeasureUP MeasureFiniteClosure
  MeasureFiniteAdditivity CauchyIndexSelectionLaws
  GaussGreenCharacteristicLimitSets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicCompactness.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@full_current_space R h2 n n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation VarMass := (@CurrentMass.value R h2 n n Full hFull).
Local Notation NMass := (@current_normal_mass R h2 n Full hFull n).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation sd A B := ((A `\` B) `|` (B `\` A)).
Variable K : smooth_compact_set hNX Full.
Local Notation K0 := (smooth_compact_carrier K).

(** Source for [gauss_green_characteristic_mass_distance]: the exact
    top-degree mass of the difference of two characteristic currents
    is the Lebesgue mass of their symmetric difference. This is the
    mass convergence used in 4.5.6, p. 479. *)
Lemma gauss_green_characteristic_mass_distance (A B : set X)
    (hA : measure_measurable Leb A) (hB : measure_measurable Leb B) :
  A `<=` K0 -> B `<=` K0 ->
  VarMass (char A hA - char B hB) = Leb (sd A B).
Proof.
move=> hAK hBK.
rewrite /euclidean_characteristic_current.
rewrite (@characteristic_current_difference_mass R h2 n n A B hA hB
  (e_lambda (@coordinate_basis R n) (ord_tuple n)) K hAK hBK).
rewrite (@euclidean_top_current_vector_mass_one R h2 n) mul1e.
symmetry; apply: (@measure_disjoint_union R X Leb (A `\` B) (B `\` A)).
- exact: (@measure_measurable_difference R X Leb hm A B hA hB).
by move=> x [_ hnb] [hb _].
Qed.

(** Source for [gauss_green_characteristic_mass_compactness]: support
    and normal-mass bounds give a mass-convergent subsequence of top
    characteristic currents, with a characteristic limit. In degree n
    there are no (n+1)-currents, so the 4.2.17 flat limit gives a mass
    Cauchy sequence and hence a measurable characteristic limit. *)
Theorem gauss_green_characteristic_mass_compactness (c : R)
    (A : nat -> set X) (hA : forall i, measure_measurable Leb (A i)) :
  @is_metric_lipschitz_neighbourhood_retract R XT Full K0 -> 0 <= c ->
  (forall i, A i `<=` K0) ->
  (forall i, @normal_currents_supported_in R h2 n Full hFull n K
    (char (A i) (hA i)) /\ (NMass (char (A i) (hA i)) <= c%:E)%E) ->
  exists (s : nat -> nat) (B : set X) (hB : measure_measurable Leb B),
    [ /\ (forall i, (i <= s i)%N), B `<=` K0 &
      forall e : R, 0 < e -> exists J, forall i, (J <= i)%N ->
        (VarMass (char (A (s i)) (hA (s i)) - char B hB) < e%:E)%E ].
Proof.
move=> hRetract hc hAK hN.
pose P i := char (A i) (hA i).
have [s [T [hs [hT hNT] hF]]] := @federer_4_2_17_1_sequence R h2 n n
  K c hRetract hc P hN.
pose normalFlat := @supported_normal_current_is_flat R h2 n n Full hFull K.
have hMass i : @current_flat_norm R h2 n n Full hFull K (T - P (s i)) =
    VarMass (T - P (s i)).
  have hDifference : @is_flat_current_supported_in R h2 n n Full hFull K
      (T - P (s i)).
    exact: (@subspace_sub R _ (@flat_current_subspace R h2 n n Full hFull K)
      _ _ (normalFlat T hT) (normalFlat _ (hN (s i)).1)).
  apply: (@flat_current_mass_equals_flat_no_fillings R h2 n n Full hFull
    K _ _ hDifference).1.
  by move=> S _ _; exact: (@current_above_dimension R h2 n n.+1 (ltnSn n)
    Full hFull S).
have hCauchy e (he : 0 < e) : exists J, forall i j,
    (J <= i)%N -> (J <= j)%N -> (Leb (sd (A (s i)) (A (s j))) < e%:E)%E.
  have he2 : 0 < e / 2 by rewrite divr_gt0 // ltr0n.
  have [J hJ] := hF _ he2.
  exists J => i j hi hj.
  have h1 := hJ i hi; rewrite hMass in h1.
  have h2' := hJ j hj; rewrite hMass in h2'.
  rewrite -(@gauss_green_characteristic_mass_distance (A (s i)) (A (s j))
    (hA (s i)) (hA (s j)) (hAK (s i)) (hAK (s j))) -/P.
  have eD : P (s i) - P (s j) = -(T - P (s i)) + (T - P (s j)).
    by rewrite opprB addrA subrK.
  rewrite eD.
  apply: le_lt_trans (current_mass_subadditive _ _) _.
  rewrite current_mass_negate [e]splitr EFinD.
  exact: lteD h1 h2'.
have [t [B [ht hB hBK hConv]]] :=
  @gauss_green_characteristic_subsequence_limit R [the choiceType of (X : Type)]
    Leb (fun i => A (s i)) K0 hm (fun i => hA (s i))
    (fun i => hAK (s i)) hCauchy.
exists (fun i => s (t i)), B, hB; constructor.
- move=> i.
  exact: leq_trans (@strict_index_sequence_dominates t ht i)
    (@strict_index_sequence_dominates s hs (t i)).
- exact hBK.
move=> e he; have [J hJ] := hConv e he.
exists J => i hi; rewrite gauss_green_characteristic_mass_distance //.
exact: hJ i hi.
Qed.
End GaussGreenCharacteristicCompactness.
