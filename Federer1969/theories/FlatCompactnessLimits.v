(** Federer (1969), 4.2.17, p. 414: "Since N is a lowersemicontinuous
    function, the set in (1) is F_K complete.  From 4.1.24 and 4.2.16 we
    see that the set in (2) is script-F_K complete."  If T_i converge to T
    in F_K, then they converge weakly (4.1.12, p. 368), and M is lower
    semicontinuous under weak convergence (4.1.5, p. 350; 4.1.7,
    p. 358).  Here the sum M(T) + M(dT) = N(T) is treated: if
    M(U_i) + M(V_i) <= b + d eventually for every d > 0 and U_i, V_i
    converge weakly to U, V, then M(U) + M(V) <= b.  Hence the limit T
    of members of N_(m,K)(R^n) n {T : N(T) <= c} with spt T in K belongs
    to this set; and if T belongs to script-F_(m,K)(R^n), then
    4.2.16(3), (2), p. 413, show that T belongs to I_(m,K)(R^n). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentFiniteMassRepresentation NormalCurrentsUP
  FlatCurrentsUP FlatCurrentFinite CurrentFlatSequenceLimitUP
  CurrentFlatSequenceLimits CurrentWeakSequenceLimit
  CurrentWeakLimitOperations CurrentMassWeakLowerLimit ExtendedLowerLimitUP
  ExtendedLowerLimit ExtendedConvergentLowerLimit
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions LipschitzNeighbourhoodRetractUP
  IntegralClosureStatements IntegralClosureUnconditional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessLimits.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation Normal p K T :=
  (@normal_currents_supported_in R h2 n Full hFull p K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Weak p u T :=
  (@is_current_weak_sequence_limit R h2 n p Full hFull u T).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).

(** Source for [flat_compactness_weak_zero]: Federer 4.1.7, p. 358, the
    constant sequence 0 converges weakly to 0; used with N(T) = M(T) in
    degree 0 for 4.2.17, p. 414. *)
Lemma flat_compactness_weak_zero p : Weak p (fun _ => 0) 0.
Proof. by move=> phi e he; exists 0%N=> L _; rewrite subrr normr0. Qed.

(** Source for [flat_compactness_half_contra]: Federer 4.2.17, p. 414,
    "N is a lowersemicontinuous function": supporting arithmetic; if
    b < x then x < b + (x - b)/2 is impossible. *)
Lemma flat_compactness_half_contra (x b : R) :
  b < x -> x < b + (x - b) / 2 -> False.
Proof. move=> ha hb; lra. Qed.

(** Source for [flat_compactness_mass_sum_lower]: Federer 4.2.17, p. 414,
    "N is a lowersemicontinuous function", from the lower semicontinuity
    of M under weak convergence (4.1.5, p. 350, 4.1.7, p. 358): if
    M(U_i) + M(V_i) <= b + d for large i whenever d > 0, and U_i, V_i
    converge weakly to U, V, then M(U) + M(V) <= b. *)
Lemma flat_compactness_mass_sum_lower p p' (u : nat -> C p)
    (v : nat -> C p') (U : C p) (V : C p') (b : R) :
  Weak p u U -> Weak p' v V ->
  (forall d : R, 0 < d -> exists N0, forall i, (N0 <= i)%N ->
    (M p (u i) + M p' (v i) <= (b + d)%:E)%E) ->
  (M p U + M p' V <= b%:E)%E.
Proof.
move=> hu hv hb.
have hU := current_mass_weak_lower_limit hu.
have hV := current_mass_weak_lower_limit hv.
have lU := extended_lower_limit_laws (fun i => M p (u i)).
have lV := extended_lower_limit_laws (fun i => M p' (v i)).
rewrite leNgt; apply/negP=> hlt.
have [a1 [a2 [h1 h2' h12]]] : exists a1 a2 : R,
    [/\ (a1%:E < M p U)%E, (a2%:E < M p' V)%E & b < a1 + a2].
  have hU0 := current_mass_nonnegative U.
  have hV0 := current_mass_nonnegative V.
  have hm1 : ((-1)%:E < (0 : \bar R))%E by rewrite lte_fin ltrN10.
  case: (ltP (M p U) +oo%E)=> hUf; last first.
    exists (b + 2), (-1); split.
    - exact: lt_le_trans (ltry _) hUf.
    - exact: lt_le_trans hm1 hV0.
    - lra.
  case: (ltP (M p' V) +oo%E)=> hVf; last first.
    exists (-1), (b + 2); split.
    - exact: lt_le_trans hm1 hU0.
    - exact: lt_le_trans (ltry _) hVf.
    - lra.
  have [x [hx0 ex]] := current_finite_mass_value hUf.
  have [y [hy0 ey]] := current_finite_mass_value hVf.
  rewrite ex ey -EFinD lte_fin in hlt.
  exists (x - (x + y - b) / 4), (y - (x + y - b) / 4).
  by rewrite ex ey !lte_fin; split; lra.
pose d := (a1 + a2 - b) / 2.
have hd : 0 < d by rewrite /d; lra.
have [N1 hN1] := hb d hd.
have [N2 hN2] := extended_lower_limit_strict_eventual lU (lt_le_trans h1 hU).
have [N3 hN3] := extended_lower_limit_strict_eventual lV (lt_le_trans h2' hV).
pose i := maxn N1 (maxn N2 N3).
have hi1 : (N1 <= i)%N by rewrite leq_maxl.
have hi2 : (N2 <= i)%N by rewrite /i (leq_trans (leq_maxl N2 N3)) ?leq_maxr.
have hi3 : (N3 <= i)%N by rewrite /i (leq_trans (leq_maxr N2 N3)) ?leq_maxr.
have hsum := lteD (hN2 i hi2) (hN3 i hi3).
have hle := lt_le_trans hsum (hN1 i hi1).
rewrite -EFinD lte_fin /d in hle.
exact: (flat_compactness_half_contra h12 hle).
Qed.

(** Source for [flat_compactness_normal_of_mass]: Federer 4.1.7, p. 358:
    a current T with spt T in the compact set K and N(T) < oo belongs to
    N_(m,K)(R^n); finite mass gives representation by integration. *)
Lemma flat_compactness_normal_of_mass m (K : Index) (T : C m) :
  spt m T `<=` smooth_compact_carrier K -> (N m T < +oo)%E -> Normal m K T.
Proof.
move=> hK hN; split; last exact: hK.
split; last exact: (current_support_compact_bound hK).
case: m T hK hN=> [|j] T hK hN.
  by split=> //; exact: current_finite_mass_representation.
have hT0 := current_mass_nonnegative T.
have hB0 := current_mass_nonnegative (bd j T).
have eN : N j.+1 T = (M j.+1 T + M j (bd j T))%E by [].
rewrite eN in hN.
split.
  apply: current_finite_mass_representation.
  exact: le_lt_trans (leeDl _ hB0) hN.
apply: current_finite_mass_representation.
exact: le_lt_trans (leeDr _ hT0) hN.
Qed.

(** Source for [flat_compactness_normal_limit]: Federer 4.2.17, p. 414,
    "Since N is a lowersemicontinuous function, the set in (1) is F_K
    complete": an F_K limit T with spt T in K of members of
    N_(m,K)(R^n) n {T: N(T) <= c} belongs to this set. *)
Lemma flat_compactness_normal_limit m (K : Index) (c : R)
    (u : nat -> C m) (T : C m) :
  (forall i, Normal m K (u i) /\ (N m (u i) <= c%:E)%E) ->
  @is_current_flat_sequence_limit R h2 n m Full hFull K u T ->
  spt m T `<=` smooth_compact_carrier K ->
  Normal m K T /\ (N m T <= c%:E)%E.
Proof.
move=> hu hLim hK.
have hW := current_flat_sequence_limit_weak hLim.
have hNT : (N m T <= c%:E)%E.
  case: m u T hu hLim hK hW=> [|j] u T hu hLim hK hW.
    have hEv : forall d : R, 0 < d -> exists N0, forall i, (N0 <= i)%N ->
        (M 0 (u i) + M 0 (0 : C 0) <= (c + d)%:E)%E.
      move=> d hd; exists 0%N=> i _.
      rewrite current_mass_zero adde0.
      apply: le_trans (hu i).2 _.
      by rewrite lee_fin lerDl ltW.
    have h := flat_compactness_mass_sum_lower hW
      (@flat_compactness_weak_zero 0%N) hEv.
    by rewrite current_mass_zero adde0 in h.
  have hWB := current_weak_limit_boundary hW.
  have hEv : forall d : R, 0 < d -> exists N0, forall i, (N0 <= i)%N ->
      (M j.+1 (u i) + M j (bd j (u i)) <= (c + d)%:E)%E.
    move=> d hd; exists 0%N=> i _.
    apply: le_trans (hu i).2 _.
    by rewrite lee_fin lerDl ltW.
  exact: flat_compactness_mass_sum_lower hW hWB hEv.
split=> //.
apply: flat_compactness_normal_of_mass hK _.
exact: le_lt_trans hNT (ltry c).
Qed.

(** Source for [flat_compactness_integral_limit]: Federer 4.2.17,
    p. 414, "From 4.1.24 and 4.2.16 we see that the set in (2) is
    script-F_K complete": an F_K limit T in script-F_(m,K)(R^n) of
    members of I_(m,K)(R^n) n {T: N(T) <= c} belongs to this set, by
    4.2.16(3) and (2), p. 413. *)
Lemma flat_compactness_integral_limit m (K : Index) (c : R)
    (u : nat -> C m) (T : C m) : Retract K ->
  (forall i, Integral m K (u i) /\ (N m (u i) <= c%:E)%E) ->
  @is_current_flat_sequence_limit R h2 n m Full hFull K u T ->
  IFlat m K T -> Integral m K T /\ (N m T <= c%:E)%E.
Proof.
move=> hR hu hLim hT.
have hu' : forall i, Normal m K (u i) /\ (N m (u i) <= c%:E)%E.
  move=> i; split; last exact: (hu i).2.
  exact: integral_current_normal_supported (hu i).1.
have hK : spt m T `<=` smooth_compact_carrier K.
  exact: flat_current_supported_support
    (integral_flat_current_is_flat_supported hT).
have [[hTN _] hNT] := flat_compactness_normal_limit hu' hLim hK.
split=> //.
have hfin : (N m T < +oo)%E := le_lt_trans hNT (ltry c).
case: m u T hu hLim hT hu' hK hTN hNT hfin=> [|j] u T hu hLim hT hu' hK hTN
  hNT hfin.
  have hM : (M 0 T < +oo)%E := hfin.
  exact: (@federer_4_2_16_3_unconditional R h2 n 0 K hR T).1 (conj hT hM).
have hT0 := current_mass_nonnegative T.
have hB0 := current_mass_nonnegative (bd j T).
have eN : N j.+1 T = (M j.+1 T + M j (bd j T))%E by [].
rewrite eN in hfin.
have hM : (M j.+1 T < +oo)%E := le_lt_trans (leeDl _ hB0) hfin.
have hMB : (M j (bd j T) < +oo)%E := le_lt_trans (leeDr _ hT0) hfin.
have hRect := (@federer_4_2_16_3_unconditional R h2 n j.+1 K hR T).1
  (conj hT hM).
exact: (@federer_4_2_16_2_unconditional R h2 n j K hR T).1 (conj hRect hMB).
Qed.

End FlatCompactnessLimits.
