(** Federer (1969), 4.2.26, p. 431. Apply the ordinary
    cubical decomposition to the corrected integral
    approximant and keep the modular multiple explicit. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentBoundary IntegralCurrentClassesUP PolyhedralCurrentUnion
  CubicalSkeleton CubicalRetraction CubicalRetractionSymmetry
  AdmissibleDeformationUP DeformationTheoremAdmissible
  DeformationTheoremWeight DeformationTheoremDecomposition
  DeformationTheoremClasses
  DeformationTheoremSupport NuDeformationOrdinaryLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationOrdinaryParts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Hypothesis hj : (j < n)%N.
(** Source for [hnOrdinaryParts]: Federer 4.2.26, p. 431,
    positive input degree forces positive ambient dimension. *)
Let hnOrdinaryParts : (0 < n)%N := leq_trans (ltn0Sn j) hj.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation intg p := (@is_integral_current R h2 n Full hFull p).
Local Notation poly p := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation v p := (@deformation_weight R n p a).
Local Notation adm p := (@is_admissible_current R h2 n (v p) p).
Local Notation admDegree p := (@is_admissible_degree_current R h2 n
  (fun x : X => @cubical_retraction_weight R n p (x + a)) p).
Local Notation push p := (@deformation_push R h2 n p p a p).
Local Notation step p := (@deformation_step R h2 n p p a p).
Local Notation chain p := (@deformation_chain R h2 n p a p).
Local Notation pOrd := (@deformation_skeleton_part R h2 n j a).
Local Notation qOrd := (@deformation_boundary_part R h2 n j a).
Local Notation sOrd := (@deformation_homotopy_part R h2 n m a).
Variables Ref Corr : C m.
Variables Bound Err Mult : C j.
Local Notation T := (Ref - Corr).
Hypothesis hTI : intg m T.
Hypothesis eBd : bd j T = Bound + Err + Mult *+ nu.
Hypothesis hT : admDegree m T.
Hypothesis hB : admDegree j (bd j T).
Hypothesis hRef : adm m Ref.
Hypothesis hCorr : adm m Corr.
Hypothesis hBound : adm j Bound.
Hypothesis hErr : adm j Err.
Hypothesis hPair : adm j (Bound + Err).
Hypothesis hMult : adm j Mult.

(** Source for [nu_deformation_adjusted_parts]: the original
    Federer 4.2.9(1), (5) and (6), pp. 406–407, give an exact
    integral deformation with a cubical skeleton part for
    the corrected approximant of 4.2.26, p. 431. *)
Lemma nu_deformation_adjusted_parts :
  [ /\ poly m (pOrd T), intg m (qOrd T), intg m.+1 (sOrd T),
    spt m (pOrd T) `<=` @cubical_skeleton R n m &
    spt j (bd j (pOrd T)) `<=` @cubical_skeleton R n j /\
    T = pOrd T + qOrd T + bd m (sOrd T) ].
Proof.
have [hP hQ hS] := @deformation_integral_positive R h2 n hnOrdinaryParts j a T
  hj ha hT hB hTI.
have [_ _ hSP hSB] := @deformation_support_positive R h2 n hnOrdinaryParts j a T
  hj ha hT hB.
split=> //.
by split=> //; exact: (@deformation_decomposition R h2 n hnOrdinaryParts j a
  T hj hT hB).
Qed.

(** Source for [nu_deformation_adjusted_formulas]: exact
    linearity of the operators of 4.2.2, pp. 397–398, applied
    to the formulas in 4.2.9, p. 407. The decomposition from
    4.2.26, p. 423 supplies the modular multiple in the
    deformation at p. 431. *)
Lemma nu_deformation_adjusted_formulas :
  [ /\ pOrd T =
     (push m Ref - step j Bound) - (push m Corr + step j Err) -
     step j Mult *+ nu,
    bd j (pOrd T) = push j Bound + push j Err + push j Mult *+ nu,
    qOrd T = chain j Bound + chain j Err + chain j Mult *+ nu &
    sOrd T = chain m Ref - chain m Corr ].
Proof.
have hTm := @deformation_current_admissible R h2 n hnOrdinaryParts j a T hT hB.
have hBj := @deformation_boundary_admissible R h2 n hnOrdinaryParts j a T hB.
have hAdT : adm m ((-1) *: Corr + Ref) by rewrite scaleN1r addrC.
have hAdL : adm j (nu%:R *: Mult + (Bound + Err)).
  by rewrite scaler_nat addrC -eBd.
have hAdPair : adm j (1 *: Bound + Err) by rewrite scale1r.
have eT' : T = (-1) *: Corr + Ref by rewrite scaleN1r addrC.
have eB' : bd j T = nu%:R *: Mult + (Bound + Err).
  by rewrite eBd scaler_nat [Mult *+ nu + _]addrC.
have hJ : (j <= n)%N := ltnW hj.
have hM : (m <= n)%N := hj.
have ePushT := @nu_deformation_push_linear R h2 n hnOrdinaryParts m m a m (-1)
  Corr Ref hM (leqnn m) (leqW hM) hCorr hRef hAdT.
have eChainT := @nu_deformation_chain_linear R h2 n hnOrdinaryParts m a m (-1)
  Corr Ref hM hCorr hRef hAdT.
have ePushL := @nu_deformation_push_linear R h2 n hnOrdinaryParts j j a j
  (nu%:R)
  Mult (Bound + Err) hJ (leqnn j) (leqW hJ) hMult hPair hAdL.
have ePushP := @nu_deformation_push_linear R h2 n hnOrdinaryParts j j a j 1
  Bound Err hJ (leqnn j) (leqW hJ) hBound hErr hAdPair.
have eStepL := @nu_deformation_step_linear R h2 n hnOrdinaryParts j j a j
  (nu%:R)
  Mult (Bound + Err) hJ (leqnn j) hJ hMult hPair hAdL.
have eStepP := @nu_deformation_step_linear R h2 n hnOrdinaryParts j j a j 1
  Bound Err hJ (leqnn j) hJ hBound hErr hAdPair.
have eChainL := @nu_deformation_chain_linear R h2 n hnOrdinaryParts j a j
  (nu%:R)
  Mult (Bound + Err) hJ hMult hPair hAdL.
have eChainP := @nu_deformation_chain_linear R h2 n hnOrdinaryParts j a j 1
  Bound Err hJ hBound hErr hAdPair.
rewrite !scale1r in ePushP eStepP eChainP.
split.
- rewrite /deformation_skeleton_part eB' eStepL eStepP.
  rewrite eT' ePushT scaleN1r scaler_nat.
  rewrite [step j Mult *+ nu + _]addrC !opprD.
  rewrite [- push m Corr + push m Ref]addrC !addrA.
  by rewrite [push m Ref - push m Corr - step j Bound]addrAC.
- rewrite (@deformation_skeleton_part_boundary R h2 n hnOrdinaryParts j a T
  hj hT hB)
    eB' ePushL ePushP scaler_nat.
  exact: addrC.
- rewrite /deformation_boundary_part eB' eChainL eChainP scaler_nat.
  exact: addrC.
rewrite /deformation_homotopy_part eT' eChainT scaleN1r.
exact: addrC.
Qed.
End NuDeformationOrdinaryParts.
