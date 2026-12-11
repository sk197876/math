(** Federer (1969), 4.2.26, p. 431. The ordinary deformation of
    adjusted approximants, and of their boundary decomposition,
    uses a common translation admissible on all its integral terms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions CubicalRetraction CubicalRetractionSymmetry
  AdmissibleDeformationUP DeformationTheoremWeight
  NuDeformationPairedTranslationAdmissible.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationPairedTranslationOrdinary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space ip).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation Adeg d a T :=
  (is_admissible_degree_current (fun x => u d (x + a)) T).
Local Notation Aall d a T :=
  (is_admissible_current (@deformation_weight R n d a) T).
Local Notation Abnd a T := (nu_deformation_natural_boundary_admissible a T).
Variable K : smooth_compact_set hNX Full.
Local Notation Intg d :=
  (@is_integral_current_supported_in R h2 n Full hFull d K).

(** Source for [integral_list_admissible_almost]: Federer 4.2.26, p. 431,
    intersect the admissibility events for a finite list. *)
Local Lemma integral_list_admissible_almost d (Ps : seq (C d)) :
  (0 < n)%N -> (d <= n)%N -> (forall P, P \in Ps -> Intg d P) ->
  measure_almost_everywhere_on Leb Cube
    [set a | forall P, P \in Ps -> Adeg d a P /\ Abnd a P /\ Aall d a P].
Proof.
move=> hn hd; elim: Ps=> [|P Ps ih] hIntegral.
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
    _ (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R n))).
  by move=> a _ _ Q; rewrite in_nil.
have hP := @nu_deformation_integral_admissible_almost R h2 n K d P hn hd
  (hIntegral P (mem_head _ _)).
have hCons Q : Q \in Ps -> Q \in P :: Ps.
  by move=> hQ; rewrite in_cons hQ orbT.
have hPs := ih (fun Q hQ => hIntegral Q (@hCons Q hQ)).
have hBoth := measure_almost_everywhere_and
  (euclidean_lebesgue_is_measure R n)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hP)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hPs).
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono
  (euclidean_lebesgue_is_measure R n) _ hBoth).
move=> a [ha hs] hCube Q; rewrite in_cons; case/orP=> [/eqP ->|hQ].
- exact: ha.
- exact: (hs hCube Q hQ).
Qed.

Variables j nu : nat.
Variables (Rs Bs : nat -> C j.+1) (Qs As Cs : nat -> C j).
Local Notation Top i := [:: Rs i; Bs i; Rs i - Bs i].
Local Notation Lower i :=
  [:: Qs i; As i; Cs i; Cs i *+ nu; Qs i + As i;
      Bd j (Rs i); Bd j (Bs i); Bd j (Rs i - Bs i)].

(** Source for [nu_deformation_paired_ordinary_admissibility]:
    each current in the ordinary decomposition of the corrected
    approximants of Federer 4.2.26, p. 431, is admissible at its
    own degree, with the normalized ordinary theorem's weight. *)
Definition nu_deformation_paired_ordinary_admissibility (a : E) :=
  forall i,
    (forall P : C j.+1, P \in Top i ->
      Adeg j.+1 a P /\ Abnd a P /\ Aall j.+1 a P) /\
    (forall P : C j, P \in Lower i ->
      Adeg j a P /\ Abnd a P /\ Aall j a P).

(** Source for [nu_deformation_paired_ordinary_admissibility_almost]:
    choose the common cubical translation required by the ordinary
    deformation in Federer 4.2.26, p. 431. Each integrable
    translated weight is taken in the current's degree. *)
Lemma nu_deformation_paired_ordinary_admissibility_almost :
  (j < n)%N ->
  (forall i, Intg j.+1 (Rs i)) -> (forall i, Intg j.+1 (Bs i)) ->
  (forall i, Intg j.+1 (Rs i - Bs i)) ->
  (forall i, Intg j (Qs i)) -> (forall i, Intg j (As i)) ->
  (forall i, Intg j (Cs i)) ->
  measure_almost_everywhere_on Leb Cube
    nu_deformation_paired_ordinary_admissibility.
Proof.
move=> hj hR hB hRB hQ hA hC.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hj.
have hd : (j <= n)%N := leq_trans (leqnSn _) hj.
have hIntTop i P : P \in Top i -> Intg j.+1 P.
  rewrite !in_cons in_nil orbF.
  by case/orP=> [/eqP ->|/orP [/eqP ->|/eqP ->]].
have hCnu i : Intg j (Cs i *+ nu).
  elim: nu => [|k hi].
    by rewrite mulr0n; exact: integral_current_zero_supported.
  by rewrite mulrS; exact: integral_current_add_supported.
have hIntLower i P : P \in Lower i -> Intg j P.
  rewrite !in_cons in_nil orbF.
  case/orP=> [/eqP -> //|/orP [/eqP -> //|/orP [/eqP -> //|]]].
  case/orP=> [/eqP -> //|/orP [/eqP ->|]].
    exact: integral_current_add_supported (hQ i) (hA i).
  case/orP=> [/eqP ->|/orP [/eqP ->|/eqP ->]];
    exact: integral_current_boundary_supported.
apply: nu_deformation_countable_cubical_event => i.
have hTop := integral_list_admissible_almost hn hj (hIntTop i).
have hLower := integral_list_admissible_almost hn hd (hIntLower i).
have hBoth := measure_almost_everywhere_and
  (euclidean_lebesgue_is_measure R n)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hTop)
  (proj1 (measure_almost_everywhere_on_implication _ _ _) hLower).
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono
  (euclidean_lebesgue_is_measure R n) _ hBoth).
by move=> a [ha hb] hCube; split; [exact: ha|exact: hb].
Qed.
End NuDeformationPairedTranslationOrdinary.
