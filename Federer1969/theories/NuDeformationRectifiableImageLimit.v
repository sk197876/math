(** Federer (1969), 4.2.26, p. 431. Mass convergence of the
    rectifiable truncation images of 4.2.2, p. 397, using the
    original rectifiable completeness of 4.1.24, p. 382. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates RealNormUP NormMetric InnerNorm NormDifferentialUP
  HilbertFormCompactness SmoothCompactSet SmoothCompactNeighbourhoods
  ArchimedeanReciprocal CurrentSpaces CurrentMassSealed CurrentSupportGeometry
  CurrentMassConvergenceUP CurrentWeakLimitOperations
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableCurrentMassSequenceLimit AdmissibleDeformationRectifiableIndex
  AdmissibleDeformationLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRectifiableImageLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation limit := (@is_admissible_limit R h2 n m U hU).
Local Notation lim := (@admissible_limit R h2 n m U hU).
Variable K : smooth_compact_set hNX U.
Variable G : R -> CT.

(** Source for [nu_admissible_rectifiable_limit]: the mass limit
    in the construction of 4.2.2, p. 397, for the rectifiable
    inputs needed in Federer 4.2.26, p. 431. Its support
    lies in every such compact carrying the cutoff images. *)
Theorem nu_admissible_rectifiable_limit :
  (forall e : R, 0 < e -> exists d : R, 0 < d /\
      forall s r : R, 0 < s -> s < d -> 0 < r -> r < d ->
        (M (G s - G r) <= e%:E)%E) ->
  (forall r, 0 < r -> Rect (G r)) ->
  (forall r, 0 < r -> spt (G r) `<=` smooth_compact_carrier K) ->
  limit G (lim G) /\ Rect (lim G) /\
  spt (lim G) `<=` smooth_compact_carrier K.
Proof.
move=> hCauchy hRect hSupport.
pose r (i : nat) : R := i.+1%:R^-1.
have hR i : 0 < r i by rewrite /r invr_gt0 ltr0n.
have hRMono i j : (i <= j)%N -> r j <= r i.
  by move=> hij; rewrite /r lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have [L hL] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have hGL i : @is_rectifiable_current_supported_in R h2 n m U hU L (G (r i)).
  exact (@rectifiable_current_interior_index R h2 n U hU m L (G (r i))
    (@hRect (r i) (hR i)) (fun x hx => hL x (@hSupport (r i) (hR i) x hx))).
have hSeq : @is_current_mass_cauchy_sequence R h2 n m U hU (fun i => G (r i)).
  move=> e he.
  have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
  have hlt : ((e / 2)%:E < e%:E)%E by rewrite lte_fin; lra.
  have [d [hd hNear]] := hCauchy _ he2.
  have [N hN] := real_reciprocal_below hd.
  exists N => i j hi hj.
  have hid := le_lt_trans (@hRMono N i hi) hN.
  have hjd := le_lt_trans (@hRMono N j hj) hN.
  exact: le_lt_trans (hNear _ _ (hR i) hid (hR j) hjd) hlt.
have [S [hSL [hSSeq hSWeak]]] :=
  @rectifiable_current_mass_cauchy_sequence_limit R h2 n m U hU L
    (fun i => G (r i)) hGL hSeq.
have hS : limit G S.
  move=> e he.
  have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
  have [d [hd hNear]] := hCauchy _ he2.
  have [N hN] := hSSeq _ he2.
  have [i hi] := real_reciprocal_below hd.
  pose j := maxn N i.
  have hjd := le_lt_trans (@hRMono i j (leq_maxr N i)) hi.
  have hSM := ltW (hN j (leq_maxl N i)).
  exists d; split; first exact hd.
  move=> v hv hvd.
  apply: le_trans (admissible_mass_difference_triangle S (G v) (G (r j))) _.
  apply: le_trans (leeD hSM (hNear _ _ (hR j) hjd hv hvd)) _.
  by rewrite -EFinD -splitr.
have hSupp : spt S `<=` smooth_compact_carrier K.
  exact (@current_weak_limit_support_compact R h2 n m U hU K
    (fun i => G (r i)) S hSWeak (fun i => @hSupport (r i) (hR i))).
have hEq := admissible_limit_eq hS.
rewrite hEq; split; first exact hS.
split; first by exists L.
exact hSupp.
Qed.
End NuDeformationRectifiableImageLimit.
