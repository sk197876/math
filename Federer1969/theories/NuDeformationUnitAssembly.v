(** Federer (1969), 4.2.26, p. 431. Glue the compact flat
    limits of the cubical terms of the corrected approximants. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentSupportGeometry
  IntegralCurrentClassesUP FlatChainsModNuCongruence FlatChainsModNuSize
  CubicalSkeleton NuDeformationCubicalFiniteGrid
  NuDeformationLimitFlat NuDeformationLimitAlgebra
  NuDeformationUnitCubicalLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitAssembly.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables nu j : nat.
Local Notation m := j.+1.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Variables K J : smooth_compact_set hNX Full.
Hypothesis hKJ : forall x, smooth_compact_carrier K x ->
  norm_domain_interior NX (smooth_compact_carrier J) x.
Local Notation Lim p := (@nu_deformation_flat_limit R h2 n Full hFull nu J p).
Local Notation Fnu p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation IFIn p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p J).
Local Notation intg p := (@is_integral_current R h2 n Full hFull p).
Local Notation Cauchy p := (@nu_deformation_cauchy R h2 n Full hFull nu J p).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation coherent p Y Z := (forall e : R, 0 < e -> exists N,
  forall i, (N <= i)%N -> (Fnu p (Y i - Z i) < e%:E)%E).
Hypothesis hNu : (0 < nu)%N.
Variable T : C m.
Variables A P Q : nat -> C m.
Variable S : nat -> C m.+1.
Variables D F : nat -> C m.
Variable G : nat -> C m.+1.
Variable B : nat -> C j.
Hypothesis hA : Lim m T A.
Hypothesis hEquation : forall i, A i = P i + Q i + bd m (S i).
Hypothesis hP : forall i, intg m (P i).
Hypothesis hPk : forall i, spt m (P i) `<=` smooth_compact_carrier K.
Hypothesis hSptP : forall i, spt m (P i) `<=` @cubical_skeleton R n m.
Hypothesis hSptB : forall i, spt j (bd j (P i)) `<=` @cubical_skeleton R n j.
Hypothesis hD : forall i, IFIn m (D i).
Hypothesis hF : forall i, IFIn m (F i).
Hypothesis hG : forall i, IFIn m.+1 (G i).
Hypothesis hDC : Cauchy m D.
Hypothesis hFC : Cauchy m F.
Hypothesis hGC : Cauchy m.+1 G.
Hypothesis hDiffP : coherent m D P.
Hypothesis hDiffB : coherent j (fun i => bd j (P i)) B.
Hypothesis hDiffQ : coherent m F Q.
Hypothesis hDiffS : coherent m.+1 G S.

(** Source for [nu_deformation_positive_unit_construction]:
    the actual decomposition of Federer 4.2.26, p. 431,
    follows by addition and boundary continuity in the
    compact factor of p. 424. Select a literal cubical
    member to represent the skeleton limit. *)
Lemma nu_deformation_positive_unit_construction :
  exists (k : nat) (Q0 : C m) (S0 : C m.+1),
    IFIn m Q0 /\ IFIn m.+1 S0 /\
    Cong m T (P k + Q0 + bd m S0) /\
    Lim m (P k) D /\ Lim j (bd j (P k)) B /\ Lim m Q0 F /\ Lim m.+1 S0 G.
Proof.
have [k [hDP hPP]] := @nu_deformation_unit_cubical_representative
  R h2 n m nu K J hKJ P D hNu hP hPk hSptP hSptB hD hDC hDiffP.
have [Q0 [hQ0 hQF]] := @nu_deformation_flat_complete R h2 n Full hFull
  nu J m F hF hFC.
have [S0 [hS0 hSG]] := @nu_deformation_flat_complete R h2 n Full hFull
  nu J m.+1 G hG hGC.
have hQQ := @nu_deformation_flat_limit_perturb R h2 n Full hFull
  J nu m Q0 F Q hQF hDiffQ.
have hSS := @nu_deformation_flat_limit_perturb R h2 n Full hFull
  J nu m.+1 S0 G S hSG hDiffS.
have hPbd := @nu_deformation_flat_limit_boundary R h2 n Full hFull
  J nu j (P k) P hPP.
have hPbdB := @nu_deformation_flat_limit_perturb R h2 n Full hFull
  J nu j (bd j (P k)) _ B hPbd hDiffB.
have hSbd := @nu_deformation_flat_limit_boundary R h2 n Full hFull
  J nu m S0 S hSS.
have hPSQ := @nu_deformation_flat_limit_add R h2 n Full hFull
  J nu m (P k) Q0 P Q hPP hQQ.
have hMain := @nu_deformation_flat_limit_add R h2 n Full hFull
  J nu m (P k + Q0) (bd m S0) _ _ hPSQ hSbd.
have eA : (fun i => P i + Q i + bd m (S i)) = A.
  by apply: funext=> i; rewrite hEquation.
rewrite eA in hMain.
have hT := @nu_deformation_flat_limit_equal_size R h2 n Full hFull
  J nu m T (P k + Q0 + bd m S0) A hA hMain.
have hCong : Cong m T (P k + Q0 + bd m S0) by exists J.
exists k, Q0, S0.
exact: (conj hQ0 (conj hS0 (conj hCong
  (conj hDP (conj hPbdB (conj hQF hSG)))))).
Qed.
End NuDeformationUnitAssembly.
