(** Federer (1969), 4.2.9(2)–(3), pp. 407–408, and 4.2.26,
    p. 431. The ordinary deformation bounds apply to the
    primary operators on the two independently chosen
    approximating currents. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentMassSealed
  CurrentIntegrationCriterion CurrentSliceFlatLength
  CubicalRetraction CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationLimit DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  DeformationTheoremMass DeformationTheoremTranslation
  NuDeformationTranslationIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitMassBounds.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation M d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation Rep d :=
  (@is_integration_representable_current R h2 n d Full hFull).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation push k a :=
  (@deformation_push R h2 n k k a k).
Local Notation step k a :=
  (@deformation_step R h2 n k k a k).
Local Notation chain k a :=
  (@deformation_chain R h2 n k a k).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation J d a hR :=
  (admissible_weight_integral (fun x => u d (x + a)) hR d).

(** Source for [nu_deformation_primary_weight_bound]:
    the translated integral in 4.2.7(1) bounds the
    ordinary deformation integral of 4.2.9, p. 406,
    used for the estimates in 4.2.26, p. 431. *)
Lemma nu_deformation_primary_weight_bound d a (T : C d) (hR : Rep d T) :
  let w := W (deformation_variation hR) d a in
  (w < +oo)%E -> (J d a hR <= w)%E.
Proof.
move=> /= hFin.
have [hM hRad] := deformation_variation_laws hR.
have hI := (nu_deformation_weighted_integral_laws d a hM hRad).1.
exact: (@deformation_translation_bound R h2 n d a d T hR _ hI hFin).2.
Qed.

(** Source for [nu_deformation_positive_primary_mass_bounds]:
    apply the four ordinary estimates of Federer 4.2.9, p. 407,
    to the two paired approximants of 4.2.26, p. 429.
    Their ordinary boundaries need not coincide. *)
Lemma nu_deformation_positive_primary_mass_bounds j a
    (T : C j.+1) (B : C j) (hT : Rep j.+1 T) (hB : Rep j B)
    (cT cB : R) :
  (j < n)%N -> Cube a ->
  is_admissible_current (v j.+1 a) T ->
  is_admissible_current (v j a) B ->
  (J j.+1 a hT <= cT%:E)%E -> (J j a hB <= cB%:E)%E ->
  [ /\ (M j.+1 (push j.+1 a T - step j a B) <=
      (n%:R ^+ j.+1 * cT + n%:R ^+ j.+1 * cB)%:E)%E,
    (M j (push j a B) <= (n%:R ^+ j * cB)%:E)%E,
    (M j.+1 (chain j a B) <= ((n.+1 - j)%:R * (n%:R ^+ j.+1 * cB))%:E)%E &
    (M j.+2 (chain j.+1 a T) <=
      ((n.+1 - j.+1)%:R * (n%:R ^+ j.+2 * cT))%:E)%E ].
Proof.
move=> hj ha hTA hBA hIT hIB.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hj.
have hLower := ltnW hj.
have hPush := deformation_push_mass_le hn hj (leqnn j.+1)
  (leqW hj) hTA hIT.
have hStep := deformation_step_mass_le hn hLower (leqnn j) hLower ha
  hBA hIB.
split.
- apply: le_trans (admissible_mass_triangle _ _) _.
  rewrite current_mass_negate EFinD.
  exact: leeD hPush hStep.
- exact: (deformation_push_mass_le hn hLower (leqnn j) (leqW hLower)
    hBA hIB).
- exact: (deformation_chain_mass_le hn hLower ha hBA hIB).
exact: (deformation_chain_mass_le hn hj ha hTA hIT).
Qed.
End NuDeformationUnitMassBounds.
