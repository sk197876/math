(** Federer (1969), 4.3.16, p. 456. Every oriented tangent cone
    at a nonzero point of an oriented cone is an oriented cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CurrentSpaces CurrentEvaluation CurrentTranslations
  CurrentTangentRescaling CurrentOrientedCone CurrentOrientedCylinder
  CurrentTangentSequence CurrentTangentComparableScales CurrentTangentConeTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentCylinder.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation act := (@current_value R h2 n Full hFull m).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation Tr z T := (@current_translation_pushforward R h2 n m z T).

(** Source for [current_tangent_offset_ratio]: the eventual positive,
    bounded ratios for the translated scales of Federer 4.3.16, p. 456. *)
Local Lemma current_tangent_offset_ratio (r a : R) :
  2 * `|a| + 1 <= r -> 0 < r-a /\ 1/2 <= (r-a)/r <= 2.
Proof.
move=> hLarge.
have hAbs := normr_ge0 a.
have hHi := ler_norm a.
have hLo : -a <= `|a| by rewrite -[X in _ <= X](normrN a); exact: ler_norm.
have hr : 0 < r by lra.
split; first by lra.
apply/andP; split.
- rewrite ler_pdivlMr //; lra.
- rewrite ler_pdivrMr //; lra.
Qed.

(** Source for [federer_4_3_16_tangent_cylinder]: Federer 4.3.16,
    p. 456. Change the scales to r_j-t/|b| to translate along the
    unit ray b/|b|. The change is eventually comparable to r_j. *)
Theorem federer_4_3_16_tangent_cylinder (T Q : C) (b : X) :
  b != 0 -> @is_oriented_current_cone R h2 n m T ->
  @is_oriented_tangent_cone R h2 n m T b Q ->
  @is_oriented_current_cylinder R h2 n m ((NX b)^-1 *: b) Q.
Proof.
move=> hb hT [_ [_ [hCone [r [hr [hEscape hLimit]]]]]].
have hB : 0 < NX b by rewrite (real_norm_positive hNX.1 hNX.2 b).
split.
  by rewrite (real_seminorm_scale hNX.1) gtr0_norm ?invr_gt0 // mulVf ?gt_eqF.
move=> t.
pose a := t/(NX b).
pose s j := if 0 < r j-a then r j-a else r j.
have hs j : 0 < s j.
  rewrite /s; case: ifP=> // _; exact: hr.
have hThreshold : 0 < (2:R) * `|a| + 1.
  have hTwo : 0 <= (2:R) by rewrite ler0n.
  exact: (ltr_wpDl (mulr_ge0 hTwo (normr_ge0 a)) ltr01).
have [K hK] := hEscape _ hThreshold.
have hSK j : (K <= j)%N -> s j = r j-a /\ 1/2 <= s j/r j <= 2.
  move=> hj; have [hp hbnd] := current_tangent_offset_ratio (hK j hj).
  by rewrite /s hp.
have hCS : @current_tangent_scales_comparable R r s.
  exists (1/2), 2, K; split; first by rewrite divr_gt0 ?ltr0n.
  by move=> j hj; exact: (hSK j hj).2.
have [_ hNew] := @federer_4_3_16_comparable_scales R h2 n m T Q b
  r s hr hs hEscape hLimit hCone hCS.
pose u := t *: ((NX b)^-1 *: b).
have hPair j : (K <= j)%N -> Tr u (Rescale b (r j) (hr j) T) = Rescale b (s j) (hs j) T.
  move=> hj.
  have hU : u = (r j-s j) *: b.
    have er : r j-(r j-a) = a by ring.
    by rewrite (hSK j hj).1 er /u scalerA /a.
  rewrite hU.
  exact: current_tangent_conic_translation_algebra hT.
change (Tr u Q = Q).
apply: current_values_extensional=> phi.
pose psi := @current_translation_test R h2 n m u phi.
rewrite current_translation_pushforward_action.
apply/eqP; rewrite -subr_eq0 -normr_eq0.
set e := `|act Q psi - act Q phi|.
case he: (e == 0)=> //.
have hE : 0 < e by rewrite lt0r he /e normr_ge0.
have hHalf : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have [I hI] := current_local_flat_sequence_limit_weak hLimit psi hHalf.
have [J hJ] := current_local_flat_sequence_limit_weak hNew phi hHalf.
pose j := maxn K (maxn I J).
have hjK : (K <= j)%N := leq_maxl _ _.
have hjI : (I <= j)%N := leq_trans (leq_maxl I J) (leq_maxr _ _).
have hjJ : (J <= j)%N := leq_trans (leq_maxr I J) (leq_maxr _ _).
have eqA : act (Rescale b (r j) (hr j) T) psi = act (Rescale b (s j) (hs j) T) phi.
  by rewrite /psi -current_translation_pushforward_action (hPair j hjK).
have h1 := hI j hjI.
have h2' := hJ j hjJ.
rewrite eqA in h1.
have hImpossible : e < e.
  have eSplit : act Q psi - act Q phi =
      (act Q psi - act (Rescale b (s j) (hs j) T) phi) +
      (act (Rescale b (s j) (hs j) T) phi - act Q phi).
    by rewrite subrKA.
  rewrite {1}/e {1}eSplit.
  apply: le_lt_trans (ler_normD _ _) _.
  rewrite [`|act Q psi - _|]distrC [e]splitr.
  exact: ltrD h1 h2'.
by rewrite ltxx in hImpossible.
Qed.
End CurrentTangentCylinder.
