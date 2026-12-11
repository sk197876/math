(** Federer (1969), 4.2.26, pp. 431–432, (4.2.16)^nu.
    A finite-mass degree-zero modular flat chain has a
    literal rectifiable representative. Its ordinary
    approximants have uniformly bounded ordinary normal
    mass in degree zero, so ordinary 4.2.17(2) applies. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralFlatSizeSealed
  BoundaryRectifiabilityLocalReplacement IntegralClosureBall
  FlatCompactnessStatement FlatCompactnessTheorem FlatCompactnessCorollary
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuSize
  NuDeformationLimitFlat NuDeformationLimitAlgebra NuDeformationUnitApproxLimit
  NuDeformationApproximationSupportPair
  NuDeformationApproximationSupportSequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureZeroGlobal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull 0%N).
Local Notation M := (@CurrentMass.value R h2 n 0%N Full hFull).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu 0%N).
Local Notation IF := (@is_integral_flat_current R h2 n Full hFull 0%N).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull 0%N).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu 0%N).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu 0%N).
Variable T : C.

(** Source for [nu_closure_zero_global_rectifiable]:
    the degree-zero assertion of the closure theorem
    (4.2.16)^nu in Federer 4.2.26, p. 431. Use the
    ordinary degree-zero compactness from 4.2.17(2),
    p. 414 on the approximation from p. 426. *)
Theorem nu_closure_zero_global_rectifiable :
  IF T -> (Mnu T < +oo)%E -> exists S : C, Rect S /\ Cong T S.
Proof.
move=> hT hMT.
have [r [hr [hKT [Rs hR]]]] :=
  @nu_deformation_support_approximation_ball R h2 n nu 0%N T hT.
pose K := @closed_ball_index R n 0 r.
have hRet := @integral_closure_ball_retract R n 0 r (ltW hr).
have hMFin := hR.1.2.2.2.1.
have [N hN] := hMFin 1 ltr01.
pose c := fine (Mnu T) + 1.
have hm0 := @nu_mass_ge0 R h2 n Full hFull nu 0%N T.
have hMf : Mnu T \is a fin_num by rewrite (ge0_fin_numE hm0).
have hc : 0 <= c by rewrite /c addr_ge0 ?ler01 //; exact: fine_ge0.
pose Ys i := Rs (N+i)%N.
have hYs i : @is_integral_current_supported_in R h2 n Full hFull 0%N K (Ys i) /\
    (@current_normal_mass R h2 n Full hFull 0%N (Ys i) <= c%:E)%E.
  split; first exact: hR.1.1.
  rewrite /current_normal_mass /c EFinD fineK //.
  exact: hN (N+i)%N (leq_addr i N).
have [sigma [S [hSigma [hI _] hS]]] :=
  @federer_4_2_17_2_sequence R h2 n 0%N K c hRet hc Ys hYs.
pose phi i := (N + sigma i)%N.
have hPhi i : (i <= phi i)%N.
  exact: leq_trans (flat_compactness_increasing_ge hSigma i) (leq_addl N
  (sigma i)).
have hSL : @nu_deformation_flat_limit R h2 n Full hFull nu K 0%N
    S (fun i => Rs (phi i)).
  move=> e he; have [N0 hN0] := hS e he.
  exists N0=> i hi.
  have [hD hDsize] := hN0 i hi.
  apply: le_lt_trans (@nu_flat_size_le_integral_flat R h2 n Full hFull K nu
    0%N _ hD) _.
  by rewrite lte_fin.
have hTL := @nu_deformation_unit_approximant_limit R h2 n Full hFull
  K K (fun x hx => hx) nu 0%N T Rs hR.2.2.1 phi hPhi.
exists S; split.
  exists K; exact: integral_current_is_rectifiable_supported hI.
exists K.
exact: (@nu_deformation_flat_limit_equal_size R h2 n Full hFull K nu 0%N
  T S (fun i => Rs (phi i)) hTL hSL).
Qed.
End NuClosureZeroGlobal.
