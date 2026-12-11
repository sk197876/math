(** Federer (1969), 4.2.26, p. 431. Approximation by the
    finite cuts preserves the Cauchy property when the
    excluded singular neighbourhoods have small cost. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces FlatChainsModNuSize FlatChainsModNuMass
  NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLimitApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Index := (smooth_compact_set hNX U).
Local Notation Fnu J := (@nu_flat_size R h2 n U hU J nu m).
Local Notation Cauchy J := (@nu_deformation_cauchy R h2 n U hU nu J m).
Variable K : Index.

(** Source for [nu_deformation_cauchy_of_approximations]:
    the flat-size triangle inequality of Federer 4.2.26,
    p. 423 combines the finite-cut limits and the costs of
    the discarded terms in the deformation on p. 431. *)
Lemma nu_deformation_cauchy_of_approximations (Y : nat -> C) :
  (forall e : R, 0 < e -> exists (Z : nat -> C) (N : nat),
    Cauchy K Z /\ forall i, (N <= i)%N -> (Fnu K (Y i - Z i) <= e%:E)%E) ->
  Cauchy K Y.
Proof.
move=> hApprox e he.
have hQuarter : 0 < (e / 2) / 2 by rewrite !divr_gt0 ?ltr0n.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [Z [N [hZ hClose]]] := hApprox _ hQuarter.
have [M hC] := hZ _ hHalf.
exists (maxn N M)=> i j hi hj.
have hiN := leq_trans (leq_maxl N M) hi.
have hjN := leq_trans (leq_maxl N M) hj.
have hiM := leq_trans (leq_maxr N M) hi.
have hjM := leq_trans (leq_maxr N M) hj.
have hOpp : (Fnu K (Z j - Y j) <= ((e / 2) / 2)%:E)%E.
  by rewrite -opprB nu_flat_size_opp; exact: hClose.
have -> : Y i - Y j = (Y i - Z i) + (Z i - Z j) + (Z j - Y j).
  by rewrite !addrA !subrK.
have hTri A B := @nu_flat_size_add_any R h2 n U hU nu K m A B.
apply: le_lt_trans (hTri _ _) _.
apply: le_lt_trans (leeD (hTri _ _) (lexx _)) _.
rewrite addeAC.
apply: le_lt_trans (leeD (leeD (hClose i hiN) hOpp) (lexx _)) _.
rewrite -EFinD -splitr.
have eRight : e%:E = ((e / 2)%:E + (e / 2)%:E)%E.
  by rewrite -EFinD -splitr.
rewrite [X in (_ < X)%E]eRight lteD2lE ?fin_numE //.
exact: hC.
Qed.
End NuDeformationLimitApproximation.
