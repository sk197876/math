(** Federer (1969), 4.2.23, p. 419: the infimum
      G(X) = inf {M(X - boundary Y) + M(Y) :
                  Y in P_(m+1)(R^n), spt Y c V}
    of the lemma (called G(X) in its proof), its subadditivity
    G(X1 + X2) <= G(X1) + G(X2), and the elementary facts on interiors,
    compact thickenings, flat norms and masses used in the proofs of
    4.2.23 and 4.2.24, pp. 419-420.  The currents are those of the
    whole space R^n (the open set U = R^n, with an arbitrary proof of its
    openness). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  SmoothCompactSet SmoothCompactInteriorThickening CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentFlatNorm CurrentFlatFiniteArithmetic CurrentSliceFlatLength
  AdmissibleDeformationLimit NormalCurrentsUP IntegralCurrentInclusions
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalMassPolyhedralInfimum.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Variable hU : forall x : X, Full x -> norm_domain_interior NX Full x.
Local Notation C p := (@current_space R h2 n Full hU p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hU).
Local Notation bd p := (@current_boundary R h2 n p Full hU).
Local Notation spt p := (@current_support R h2 n Full hU p).
Local Notation F p K := (@current_flat_norm R h2 n p Full hU K).
Local Notation normal p := (@is_normal_current R h2 n Full hU p).
Local Notation polyhedral p := (@is_polyhedral_current R h2 n p Full hU).
Local Notation Index := (smooth_compact_set hNX Full).

(** Source for [norm_domain_interior_open]: the interior Int A used in
    Federer 4.2.23, p. 419 ("C c Int K") and 4.2.24, p. 420
    ("spt T c Int K", "spt Y c Int K"), is open: every point of Int A
    lies in Int (Int A).  Supporting lemma (3.1.1, p. 209 defines the
    interior points by balls). *)
Lemma norm_domain_interior_open (A : set X) x :
  norm_domain_interior NX A x ->
  norm_domain_interior NX (norm_domain_interior NX A) x.
Proof.
move=> [r [hr hA]]; exists r; split=> // h hh.
exists (r - NX h); split; first by rewrite subr_gt0.
move=> k hk; rewrite -addrA; apply: hA.
apply: le_lt_trans (inner_norm_triangle _ h k) _.
by rewrite -ltrBrDl.
Qed.

(** Source for [compact_open_interior_thickening]: the choices
    "select a compact set K c V for which C c Int K" in the proof of
    Federer 4.2.23, p. 419, and "we choose a compact set C c Int K for
    which spt T c Int C" in the proof of 4.2.24, p. 420: a compact set
    A in an open set W lies in the interior of a compact set D c W.
    Supporting lemma, from the thickening of compact sets in 4.1.2. *)
Lemma compact_open_interior_thickening (W : set X)
    (hW : forall x, W x -> norm_domain_interior NX W x) (A : set X) :
  compact [set x : XT | A x] -> A `<=` W ->
  exists D : Index,
    (forall x, A x -> norm_domain_interior NX (smooth_compact_carrier D) x)
    /\ smooth_compact_carrier D `<=` W.
Proof.
move=> hA hAW.
pose KA := @Build_smooth_compact_set R X NX hNX W A hAW hA.
have [r [hr [D [_ hD]]]] := @smooth_compact_interior_thickening R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W hW KA.
exists (@Build_smooth_compact_set R X NX hNX Full (smooth_compact_carrier D)
  (fun _ _ => Logic.I) (smooth_compact_is_compact D)).
split=> /=; last exact: smooth_compact_in_domain D.
move=> x hx; exists r; split=> // h hh.
apply: (hD (x + h) x hx).
by rewrite (addrC x h) addrK; exact: ltW.
Qed.

(** Source for [current_flat_norm_negate]: F_K(-T) = F_K(T), also for
    infinite values; the flat norm F_K of Federer 4.1.12, p. 367, is a
    seminorm.  Supporting lemma for the differences X - P and P - T in
    4.2.23, p. 419, and 4.2.24, p. 420. *)
Lemma current_flat_norm_negate (K : Index) p (T : C p) :
  F p K (- T) = F p K T.
Proof.
have hfin := @current_flat_finite_negate R h2 n p Full hU K.
case: (ltP (F p K T) +oo%E) => hT; first exact: hfin.
case: (ltP (F p K (- T)) +oo%E) => hNT.
  have := hfin (- T) hNT; rewrite opprK => hEq.
  by move: hNT; rewrite -hEq => /lt_le_trans/(_ hT); rewrite ltxx.
apply/eqP; rewrite eq_le; apply/andP; split.
- exact: le_trans (leey (F p K (- T))) hT.
- exact: le_trans (leey (F p K T)) hNT.
Qed.

(** Source for [current_flat_norm_difference_swap]: F_K(A - B) =
    F_K(B - A), used for F_K(P - T) in Federer 4.2.24, p. 420, and for
    F_K(X - dN - P1) in 4.2.23, p. 419.  Supporting lemma. *)
Lemma current_flat_norm_difference_swap (K : Index) p (A B : C p) :
  F p K (A - B) = F p K (B - A).
Proof. by rewrite -current_flat_norm_negate opprB. Qed.

(** Source for [normal_current_mass_real]: a normal current has finite
    mass (4.1.7, p. 358), so its mass is the real number fine (M T);
    used to compute with the masses in the proofs of Federer 4.2.23,
    p. 419, and 4.2.24, p. 420.  Supporting lemma. *)
Lemma normal_current_mass_real p (T : C p) :
  normal p T -> M p T = (fine (M p T))%:E /\ 0 <= fine (M p T).
Proof.
move=> hT.
have h0 := @current_mass_nonnegative R h2 n p Full hU T.
have hfin := (@normal_current_flat_finite_mass R h2 n p Full hU T hT).2.
by split; [rewrite fineK // ge0_fin_numE | exact: fine_ge0].
Qed.

(** Source for [polyhedral_filling_infimum]: the infimum
      inf {M(X - boundary Y) + M(Y) : Y in P_(m+1)(R^n), spt Y c V}
    of Federer 4.2.23, p. 419, statement, called G(X) in its proof.
    Definition; it takes values in [0, +oo]. *)
Definition polyhedral_filling_infimum p (V : set X) (Z : C p) : \bar R :=
  ereal_inf [set (M p (Z - bd p Y) + M p.+1 Y)%E | Y in
    [set Y : C p.+1 | polyhedral p.+1 Y /\ spt p.+1 Y `<=` V]].

(** Source for [polyhedral_filling_infimum_le]: every admissible Y gives
    the upper bound G(X) <= M(X - boundary Y) + M(Y) for the infimum of
    Federer 4.2.23, p. 419.  Supporting lemma. *)
Lemma polyhedral_filling_infimum_le p (V : set X) (Z : C p) (Y : C p.+1) :
  polyhedral p.+1 Y -> spt p.+1 Y `<=` V ->
  (polyhedral_filling_infimum V Z <= M p (Z - bd p Y) + M p.+1 Y)%E.
Proof. by move=> hY hYV; apply: ereal_inf_lbound; exists Y. Qed.

(** Source for [polyhedral_filling_infimum_nonnegative]: G(X) >= 0 for
    the infimum of Federer 4.2.23, p. 419, an infimum of sums of masses.
    Supporting lemma. *)
Lemma polyhedral_filling_infimum_nonnegative p (V : set X) (Z : C p) :
  (0 <= polyhedral_filling_infimum V Z)%E.
Proof.
apply: le_ereal_inf_tmp => _ [Y _ <-].
by apply: adde_ge0; exact: current_mass_nonnegative.
Qed.

(** Source for [polyhedral_filling_infimum_le_mass]: G(X) <= M(X), from
    the admissible chain Y = 0 in the infimum of Federer 4.2.23, p. 419.
    Supporting lemma. *)
Lemma polyhedral_filling_infimum_le_mass p (V : set X) (Z : C p) :
  (polyhedral_filling_infimum V Z <= M p Z)%E.
Proof.
have hY0 : polyhedral p.+1 0 := @polyhedral_union_zero R h2 n p.+1 Full hU.
have hS0 : spt p.+1 0 `<=` V.
  move=> x hx; have := @current_support_zero_subset R h2 n p.+1 Full hU
    (@smooth_compact_empty R X NX hNX Full) x hx.
  by [].
have := polyhedral_filling_infimum_le Z hY0 hS0.
by rewrite linear0 subr0 current_mass_zero adde0.
Qed.

(** Source for [polyhedral_filling_admissible_add]: the admissible
    chains Y in P_(m+1)(R^n) with spt Y c V of Federer 4.2.23, p. 419,
    are closed under addition.  Supporting lemma. *)
Lemma polyhedral_filling_admissible_add p (V : set X) (Y1 Y2 : C p.+1) :
  polyhedral p.+1 Y1 /\ spt p.+1 Y1 `<=` V ->
  polyhedral p.+1 Y2 /\ spt p.+1 Y2 `<=` V ->
  polyhedral p.+1 (Y1 + Y2) /\ spt p.+1 (Y1 + Y2) `<=` V.
Proof.
move=> [hY1 hV1] [hY2 hV2]; split.
  have := @polyhedral_union_linear_combination R h2 n p.+1 Full hU 1 Y1 Y2
    hY1 hY2.
  by rewrite scale1r.
move=> x hx.
have := @current_support_linear_union R h2 n p.+1 Full hU 1 Y1 Y2 x.
rewrite scale1r => /(_ hx) [/hV1|/hV2] //.
Qed.

(** Source for [polyhedral_filling_infimum_add]: the subadditivity
      G(X1 + X2) <= G(X1) + G(X2)
    used in the last display of the proof of Federer 4.2.23, p. 419,
    "G(X) <= G(P1 + dP2) + G(X - P1 - dP2)".  Supporting lemma. *)
Lemma polyhedral_filling_infimum_add p (V : set X) (Z1 Z2 : C p) :
  (polyhedral_filling_infimum V (Z1 + Z2) <=
    polyhedral_filling_infimum V Z1 + polyhedral_filling_infimum V Z2)%E.
Proof.
set G1 := polyhedral_filling_infimum V Z1.
set G2 := polyhedral_filling_infimum V Z2.
have hG1 : (0 <= G1)%E := polyhedral_filling_infimum_nonnegative V Z1.
have hG2 : (0 <= G2)%E := polyhedral_filling_infimum_nonnegative V Z2.
case: (ltP G1 +oo%E) => hfin1; last first.
  have -> : G1 = +oo%E by apply/eqP; rewrite eq_le leey.
  by rewrite addye ?leey // gt_eqF // (lt_le_trans _ hG2) ?ltNy0.
case: (ltP G2 +oo%E) => hfin2; last first.
  have -> : G2 = +oo%E by apply/eqP; rewrite eq_le leey.
  by rewrite addey ?leey // gt_eqF // (lt_le_trans _ hG1) ?ltNy0.
have hf1 : G1 \is a fin_num by rewrite ge0_fin_numE.
have hf2 : G2 \is a fin_num by rewrite ge0_fin_numE.
apply/lee_addgt0Pr => e he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [_ [Y1 hY1 <-] hc1] := lb_ereal_inf_adherent he2 hf1.
have [_ [Y2 hY2 <-] hc2] := lb_ereal_inf_adherent he2 hf2.
apply: le_trans (polyhedral_filling_infimum_le _
  (polyhedral_filling_admissible_add hY1 hY2).1
  (polyhedral_filling_admissible_add hY1 hY2).2) _.
have hsplit : Z1 + Z2 - bd p (Y1 + Y2) =
    (Z1 - bd p Y1) + (Z2 - bd p Y2).
  by rewrite linearD opprD addrACA.
rewrite hsplit.
apply: le_trans (leeD (admissible_mass_triangle _ _)
  (admissible_mass_triangle _ _)) _.
rewrite addeACA.
apply: le_trans (leeD (ltW hc1) (ltW hc2)) _.
by rewrite addeACA -EFinD -splitr.
Qed.
End NormalMassPolyhedralInfimum.
