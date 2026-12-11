(** Federer (1969), 4.2.26, p. 431. Each corrected
    approximant yields a literal cubical current on the
    common compact and satisfies the ordinary decomposition. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentSupportGeometry
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  PolyhedralCurrentUnion CubicalSkeleton CubicalRetractionSymmetry
  EuclideanClosedSupportTube
  DeformationTheoremDecomposition DeformationTheoremSupport
  DeformationTheoremClasses
  NuDeformationPairedTranslationOrdinary NuDeformationOrdinaryParts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitCorrectedTerms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Hypothesis hj : (j < n)%N.
(** Source for [hnUnitCorrectedTerms]: Federer 4.2.26, p. 431,
    positive input degree forces positive ambient dimension. *)
Let hnUnitCorrectedTerms : (0 < n)%N := leq_trans (ltn0Sn j) hj.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable K : smooth_compact_set hNX Full.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation pOrd := (@deformation_skeleton_part R h2 n j a).
Local Notation qOrd := (@deformation_boundary_part R h2 n j a).
Local Notation sOrd := (@deformation_homotopy_part R h2 n m a).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Local Notation intIn p :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation poly p := (@is_integral_polyhedral_current R h2 n p Full hFull).
Variables Rs Bs : nat -> C m.
Variables Qs As Cs : nat -> C j.
Hypothesis hAdjusted : forall i, intIn m (Rs i - Bs i).
Hypothesis hOrd :
  @nu_deformation_paired_ordinary_admissibility R h2 n j nu Rs Bs Qs As Cs a.
Local Notation A i := (Rs i - Bs i).

(** Source for [nu_deformation_unit_corrected_terms]:
    the original deformation of 4.2.9(1), (4)–(6),
    pp. 406–407 applied to the integral correction of the
    paired approximants, Federer 4.2.26, p. 431. *)
Lemma nu_deformation_unit_corrected_terms i :
  [ /\ poly m (pOrd (A i)),
    spt m (pOrd (A i)) `<=` tube (smooth_compact_carrier K),
    spt m (pOrd (A i)) `<=` @cubical_skeleton R n m,
    spt j (bd j (pOrd (A i))) `<=` @cubical_skeleton R n j &
    A i = pOrd (A i) + qOrd (A i) + bd m (sOrd (A i)) ].
Proof.
have [hTop hLower] := hOrd i.
have hAdjK : A i \in [:: Rs i; Bs i; A i] by rewrite !inE eqxx !orbT.
have hBdK : bd j (A i) \in
    [:: Qs i; As i; Cs i; Cs i *+ nu; Qs i + As i;
      bd j (Rs i); bd j (Bs i); bd j (A i)] by rewrite !inE eqxx !orbT.
have hAdj := (hTop _ hAdjK).1.
have hBd := (hLower _ hBdK).1.
have hGlobal : @is_integral_current R h2 n Full hFull m (A i).
  by exists K; exact: hAdjusted.
have [hP _ _] := @deformation_integral_positive R h2 n hnUnitCorrectedTerms j
  a (A i)
  hj ha hAdj hBd hGlobal.
have [hTube _ hSpt hSptB] := @deformation_support_positive R h2 n
  hnUnitCorrectedTerms
  j a (A i) hj ha hAdj hBd.
split=> //; last exact: (@deformation_decomposition R h2 n
  hnUnitCorrectedTerms j a (A i) hj
  hAdj hBd).
move=> x hx.
have hSupport := @rectifiable_current_support R h2 n m Full hFull K (A i)
  (integral_current_is_rectifiable_supported (hAdjusted i)).
exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hSupport
  (lexx _) x (hTube x (or_introl hx))).
Qed.
End NuDeformationUnitCorrectedTerms.
