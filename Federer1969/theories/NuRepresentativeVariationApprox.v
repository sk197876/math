(** Federer (1969), 4.2.26, p. 430. If a rectifiable T has
    M^nu(T) = M(T), ordinary mass approximants give the
    compact-index approximating sequence of pp. 426–427. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentMassBasic
  CurrentVariationSubadditive CurrentSliceFlatLength
  RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableImageIntegral IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuBoundaryApprox.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NuRepresentativeVariationApprox.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation KX := (smooth_compact_set hNX U).
Local Notation rect K :=
  (@is_rectifiable_current_supported_in R h2 n m U hU K).
Local Notation intg K :=
  (@is_integral_current_supported_in R h2 n U hU m K).
Local Notation Fnu K := (@nu_flat_size R h2 n U hU K nu m).
Local Notation q i := ((2^-1 : R) ^+ i).

(** Source for [nu_representative_variation_approximating_sequence]:
    supporting construction for the variation equality in Federer
    4.2.26, p. 430. The mass density of integral currents (4.1.24,
    p. 382) gives geometrically small errors on a single compact.
    Then F^nu is at most the ordinary mass of each difference, and
    the M^nu lower bound follows from lower semicontinuity (p. 427). *)
Lemma nu_representative_variation_approximating_sequence (K : KX) (T : C) :
  rect K T -> Mnu T = M T ->
  exists Ps : nat -> C,
    @nu_approximating_sequence R h2 n U hU nu K m T Ps /\
    forall i, (M (Ps i - T) <= (q i)%:E)%E.
Proof.
move=> hTR hMass.
have hq0 i : 0 < q i by rewrite exprn_gt0 // invr_gt0; lra.
have hqS i : q i.+1 = q i / 2 by rewrite exprS mulrC.
have hStep i : exists P : C, intg K P /\ (M (T - P) < (q i)%:E)%E.
  exact: (@integral_current_mass_dense_in_rectifiable R h2 n U hU K m T
    hTR (q i) (hq0 i)).
have [Ps hPs] := choice hStep.
have hPI i : intg K (Ps i) := (hPs i).1.
have hPR i : rect K (Ps i) := integral_current_is_rectifiable_supported
  (hPI i).
have hErr i : (M (Ps i - T) <= (q i)%:E)%E.
  rewrite -opprB current_mass_negate.
  exact: ltW (hPs i).2.
have hF i : (Fnu K (Ps i - T) <= (q i)%:E)%E.
  apply: le_trans _ (hErr i).
  apply: (@nu_flat_size_le_rect_mass R h2 n U hU nu K m).
  apply: (rectifiable_current_add (hPR i)).
  exact: rectifiable_current_negate hTR.
have hFopp i : (Fnu K (T - Ps i) <= (q i)%:E)%E.
  rewrite -opprB nu_flat_size_opp.
  exact: hF i.
have hMP i : (M (Ps i) <= Mnu T + (q i)%:E)%E.
  rewrite hMass.
  have hSum : T + (Ps i - T) = Ps i by rewrite addrC subrK.
  apply: le_trans _ (leeD (lexx _) (hErr i)).
  by rewrite -{1}hSum; exact: current_mass_subadditive.
have hIF := rectifiable_current_is_integral_flat_supported hTR.
exists Ps; split; last exact: hErr.
split; first exact: hPI.
split.
  exists 3 => N.
  have hsum J : (\sum_(i < J) Fnu K (Ps i.+1 - Ps i)
      <= (3 - 3 * q J)%:E)%E.
    elim: J => [|J ih].
      by rewrite big_ord0 expr0 lee_fin; lra.
    rewrite big_ord_recr /=.
    have -> : Ps J.+1 - Ps J = (Ps J.+1 - T) + (T - Ps J).
      by rewrite addrA subrK.
    have hAdd := @nu_flat_size_add_any R h2 n U hU nu K m
      (Ps J.+1 - T) (T - Ps J).
    apply: (le_trans (leeD ih hAdd)).
    apply: le_trans (leeD (lexx _) (leeD (hF J.+1) (hFopp J))) _.
    by rewrite -!EFinD lee_fin hqS; lra.
  apply: le_trans (hsum N) _.
  by rewrite lee_fin; have := hq0 N; lra.
split.
  move=> e he; have [N hN] := nu_mass_geometric_small he.
  exists N => i hi; apply: le_trans (hF i) _.
  by rewrite lee_fin ltW // hN.
split.
  move=> e he; have [N hN] := nu_mass_geometric_small he.
  exists N => i hi; apply: le_trans (hMP i) _.
  by apply: leeD (lexx _) _; rewrite lee_fin ltW // hN.
move=> t ht.
have [eta [heta hlsc]] := federer_4_2_26_mass_lower_semicontinuous hIF ht.
have [N hN] := nu_mass_geometric_small heta.
exists N => i hi.
apply: lt_le_trans (nu_mass_le_rect_mass nu (hPR i)).
apply: hlsc.
  exact: rectifiable_current_is_integral_flat_supported (hPR i).
apply: le_lt_trans (hF i) _.
by rewrite lte_fin hN.
Qed.
End NuRepresentativeVariationApprox.
