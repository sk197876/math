(** Federer (1969), 4.2.26, p. 431. Recover a literal
    integral cubical term representing the modular limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  IntegralCurrentClassesUP FlatChainsModNuSize FlatChainsModNuMass
  CubicalSkeleton NuDeformationCubicalFiniteGrid NuDeformationCubicalFiniteLimit
  NuDeformationLimitFlat NuDeformationLimitAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitCubicalLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables m nu : nat.
Variable K J : smooth_compact_set hNX Full.
Hypothesis hKJ : forall x, smooth_compact_carrier K x ->
  norm_domain_interior NX (smooth_compact_carrier J) x.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Fnu := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation IFIn := (@is_integral_flat_current_supported_in R h2 n Full
  hFull m J).
Local Notation Lim := (@nu_deformation_flat_limit R h2 n Full hFull nu J m).
Local Notation Cauchy := (@nu_deformation_cauchy R h2 n Full hFull nu J m).
Variables P Y : nat -> C.
Hypothesis hNu : (0 < nu)%N.
Hypothesis hP : forall i, @is_integral_current R h2 n Full hFull m (P i).
Hypothesis hK : forall i, spt (P i) `<=` smooth_compact_carrier K.
Hypothesis hS : forall i, spt (P i) `<=` @cubical_skeleton R n m.
Hypothesis hB : forall i, @nu_deformation_cubical_boundary_support R h2 n m
  (P i).
Hypothesis hY : forall i, IFIn (Y i).
Hypothesis hYC : Cauchy Y.
Hypothesis hE : forall e : R, 0 < e -> exists N, forall i, (N <= i)%N ->
  (Fnu (Y i - P i) < e%:E)%E.

(** Source for [nu_deformation_unit_cubical_representative]:
    a Cauchy sequence of integral cubical terms has a limit
    represented by one of its original members because the
    compact carrier meets finitely many cells. This is the
    literal cubical P in the deformation on p. 431, using
    Federer 4.2.5, p. 402. *)
Lemma nu_deformation_unit_cubical_representative :
  exists j, Lim (P j) Y /\ Lim (P j) P.
Proof.
have [W [_ hW]] := @nu_deformation_flat_complete R h2 n Full hFull nu J m
  Y hY hYC.
have hWP := @nu_deformation_flat_limit_perturb R h2 n Full hFull
  J nu m W Y P hW hE.
have hWP' e : 0 < e -> exists N, forall i, (N <= i)%N ->
    (Fnu (P i - W) <= e%:E)%E.
  move=> he; have [N hN] := hWP _ he; exists N=> i hi.
  by rewrite -opprB nu_flat_size_opp; exact: ltW (hN i hi).
have [j hj] := @nu_deformation_cubical_finite_limit R h2 n m nu K J
  hKJ P hNu hP hK hS hB W hWP'.
have hMove (A : nat -> C) : Lim W A -> Lim (P j) A.
  move=> hA e he; have [N hN] := hA _ he; exists N=> i hi.
  have -> : P j - A i = (P j - W) + (W - A i) by rewrite addrA subrK.
  apply: le_lt_trans (@nu_flat_size_add_any R h2 n Full hFull nu J m _ _) _.
  rewrite -[P j - W]opprB nu_flat_size_opp hj add0e.
  exact: hN.
by exists j; split; exact: hMove.
Qed.
End NuDeformationUnitCubicalLimit.
