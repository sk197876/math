(** Federer (1969), 4.2.26, pp. 423–424 and 431.
    Algebra of the fixed-compact flat-size limits used
    to assemble the modular deformation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary IntegralCurrentClassesUP
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuBoundary
  NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLimitAlgebra.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variable nu : nat.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation bd m := (@current_boundary R h2 n m U hU).
Local Notation Fnu m := (@nu_flat_size R h2 n U hU K nu m).
Local Notation Cauchy m := (@nu_deformation_cauchy R h2 n U hU nu K m).
Local Notation Lim m := (@nu_deformation_flat_limit R h2 n U hU nu K m).

(** Source for [nu_deformation_cauchy_add]: addition preserves
    Cauchy sequences for the flat pseudodistance of Federer
    4.2.26, p. 424, in the sum of steps on p. 431. *)
Lemma nu_deformation_cauchy_add m (Y Z : nat -> C m) :
  Cauchy m Y -> Cauchy m Z -> Cauchy m (fun i => Y i + Z i).
Proof.
move=> hY hZ e he.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N hN] := hY _ hHalf.
have [M hM] := hZ _ hHalf.
exists (maxn N M)=> i j hi hj /=.
rewrite opprD addrACA.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
have hYij := hN i j (leq_trans (leq_maxl N M) hi)
  (leq_trans (leq_maxl N M) hj).
have hZij := hM i j (leq_trans (leq_maxr N M) hi)
  (leq_trans (leq_maxr N M) hj).
have hB := lteD hYij hZij.
by rewrite -EFinD -splitr in hB.
Qed.

(** Source for [nu_deformation_cauchy_finite_sum]: a finite
    sum of cubical homotopy steps remains Cauchy, from the
    subadditivity of Federer 4.2.26, p. 423, for p. 431. *)
Lemma nu_deformation_cauchy_finite_sum m (I : seq nat) (Y : nat -> nat -> C m) :
  (forall j, j \in I -> Cauchy m (Y j)) ->
  Cauchy m (fun i => \sum_(j <- I) Y j i).
Proof.
elim: I=> [|j I ih] hY.
  move=> e he; exists 0%N=> i k _ _.
  by rewrite !big_nil subrr nu_flat_size_zero lte_fin.
have hJ := hY j (mem_head j I).
have hI : Cauchy m (fun i => \sum_(j <- I) Y j i).
  apply: ih => l hl; apply: hY.
  by rewrite inE hl orbT.
have e : (fun i => \sum_(l <- j :: I) Y l i) =
    (fun i => Y j i + \sum_(l <- I) Y l i).
  by apply: funext=> i; rewrite big_cons.
by rewrite e; exact: nu_deformation_cauchy_add hJ hI.
Qed.

(** Source for [nu_deformation_flat_limit_add]: modular
    flat limits preserve addition and the decomposition
    in the deformation on p. 431, by the flat size law
    of Federer 4.2.26, p. 423. *)
Lemma nu_deformation_flat_limit_add m (P Q : C m) (Y Z : nat -> C m) :
  Lim m P Y -> Lim m Q Z -> Lim m (P + Q) (fun i => Y i + Z i).
Proof.
move=> hY hZ e he.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N hN] := hY _ hHalf.
have [M hM] := hZ _ hHalf.
exists (maxn N M)=> i hi /=.
rewrite opprD addrACA.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
have hB := lteD (hN i (leq_trans (leq_maxl N M) hi))
  (hM i (leq_trans (leq_maxr N M) hi)).
by rewrite -EFinD -splitr in hB.
Qed.

(** Source for [nu_deformation_flat_limit_boundary]: the
    actual boundary map is a contraction for the flat
    size, Federer 4.2.26, p. 424, used on p. 431. *)
Lemma nu_deformation_flat_limit_boundary j (P : C j.+1) (Y : nat -> C j.+1) :
  Lim j.+1 P Y -> Lim j (bd j P) (fun i => bd j (Y i)).
Proof.
move=> hY e he; have [N hN] := hY e he.
exists N=> i hi /=; rewrite -raddfB.
apply: le_lt_trans _ (hN i hi).
exact: (@federer_4_2_26_boundary_bound R h2 n U hU K nu j).
Qed.

(** Source for [nu_deformation_flat_limit_perturb]: errors
    tending to zero in the flat size preserve the limits
    of Federer 4.2.26, p. 424, used on p. 431. *)
Lemma nu_deformation_flat_limit_perturb m (P : C m) (Y Z : nat -> C m) :
  Lim m P Y ->
  (forall e : R, 0 < e -> exists N, forall i, (N <= i)%N ->
    (Fnu m (Y i - Z i) < e%:E)%E) ->
  Lim m P Z.
Proof.
move=> hY hZ e he.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N hN] := hY _ hHalf.
have [M hM] := hZ _ hHalf.
exists (maxn N M)=> i hi.
have -> : P - Z i = (P - Y i) + (Y i - Z i) by rewrite addrA subrK.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
have hB := lteD (hN i (leq_trans (leq_maxl N M) hi))
  (hM i (leq_trans (leq_maxr N M) hi)).
by rewrite -EFinD -splitr in hB.
Qed.

(** Source for [nu_deformation_flat_limit_equal_size]:
    the two representatives of a fixed-compact limit
    have flat distance zero, Federer 4.2.26, p. 424. *)
Lemma nu_deformation_flat_limit_equal_size m (P Q : C m) (Y : nat -> C m) :
  Lim m P Y -> Lim m Q Y -> Fnu m (P - Q) = 0%E.
Proof.
move=> hP hQ.
apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
apply/lee_addgt0Pr=> e he; rewrite add0e.
have hHalf : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N hN] := hP _ hHalf.
have [M hM] := hQ _ hHalf.
pose i := maxn N M.
have -> : P - Q = (P - Y i) + (Y i - Q) by rewrite addrA subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
rewrite -[Y i - Q]opprB nu_flat_size_opp.
have hB := lteD (hN i (leq_maxl _ _)) (hM i (leq_maxr _ _)).
by rewrite -EFinD -splitr in hB; exact: ltW.
Qed.

(** Source for [nu_deformation_flat_size_add_multiple]:
    the literal nu multiple vanishes in the fixed-compact
    quotient of Federer 4.2.26, p. 424, used on p. 431. *)
Lemma nu_deformation_flat_size_add_multiple m (P Q : C m) :
  @is_integral_flat_current_supported_in R h2 n U hU m K Q ->
  Fnu m (P + Q *+ nu) = Fnu m P.
Proof.
move=> hQ.
have e := @nu_flat_size_multiple R h2 n U hU K nu m Q hQ.
apply/eqP; rewrite eq_le; apply/andP; split.
  have h := @nu_flat_size_add_any R h2 n U hU nu K m P (Q *+ nu).
  by rewrite e adde0 in h.
have h := @nu_flat_size_add_any R h2 n U hU nu K m (P + Q *+ nu) (- (Q *+ nu)).
by rewrite addrK nu_flat_size_opp e adde0 in h.
Qed.
End NuDeformationLimitAlgebra.
