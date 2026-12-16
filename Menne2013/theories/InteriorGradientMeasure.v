(** Menne (2013), Theorem 3.4, pp. 723–724. The restricted Lp
    norm of a gradient length satisfies the finite-cover bound in
    Simon's argument. Monotonicity extends it to every subset
    by taking the supremum over its measurable subsets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureSplit
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm TotalScalarCutoff
  FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorGradientMeasure.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Variable f : X -> R.
Hypothesis hf : total_scalar_lp mu p%:E f.
Hypothesis hNonnegative : forall x, 0 <= f x.
Local Notation M A := (measure_measurable mu A).
Local Notation norm nu := (finite_total_scalar_lp_norm nu p%:E).
Local Notation N A := (norm (measure_restrict mu A) f).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation W := (@finite_total_scalar_lp_norm_laws R X mu hm p%:E).
Local Notation cut A := (total_scalar_cutoff A f).

Local Lemma piece_lp A : M A -> L (cut A) /\ norm mu (cut A) = N A.
Proof.
move=> hA.
have [hLp _] := @gt_7_2_restriction_lp_bound R X mu hm p hp A hA f hf.
exact: (@gt_7_2_zero_extension_lp_isometry R X mu hm p hp A hA f hLp).
Qed.

Local Lemma positive_piece A x : 0 <= cut A x.
Proof.
case: (pselect (A x))=> hA.
- by rewrite total_scalar_cutoff_on //; exact: hNonnegative.
by rewrite total_scalar_cutoff_off.
Qed.

Local Lemma piece_monotone A D : M A -> M D -> A `<=` D -> N A <= N D.
Proof.
move=> hA hD hAD.
have [hLA eA] := piece_lp hA.
have [hLD eD] := piece_lp hD.
rewrite -eA -eD.
apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hLA hLD)=> x.
rewrite !ger0_norm ?positive_piece //.
case: (pselect (A x))=> hx.
- by rewrite !total_scalar_cutoff_on //; exact: hAD.
by rewrite total_scalar_cutoff_off //; exact: positive_piece.
Qed.

Theorem menne_3_4_gradient_norm_finite_cover (J : finType) (D : J -> set X) A :
  M A -> (forall j, M (D j)) -> A `<=` \bigcup_j D j -> N A <= \sum_j N (D j).
Proof.
move=> hA hD hCover.
have [hLA eA] := piece_lp hA.
have hPieces j := piece_lp (hD j).
have [hSum hBound] : L (fun x => \sum_j cut (D j) x) /\
    norm mu (fun x => \sum_j cut (D j) x) <= \sum_j N (D j).
  have hSeq (s : seq J) : L (fun x => \sum_(j <- s) cut (D j) x) /\
      norm mu (fun x => \sum_(j <- s) cut (D j) x) <= \sum_(j <- s) N (D j).
    elim: s=> [|j s [hLs hNs]].
    - have e : (fun x : X => \sum_(j <- [::]) cut (D j) x) = (fun _=>0).
        by apply: funext=> x; rewrite big_nil.
      have hpE : (1 <= p%:E)%E by rewrite lee_fin.
      rewrite e big_nil; split; first exact: (@total_scalar_lp_zero R X mu hm p%:E hpE).
      by rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_zero R X mu hm p%:E hpE).
    have e : (fun x => \sum_(i <- j::s) cut (D i) x) =
        (fun x => cut (D j) x+\sum_(i <- s) cut (D i) x) by apply: funext=> x; rewrite big_cons.
    rewrite e big_cons; split; first exact: (@total_scalar_lp_add R X mu hm p%:E _ _ (hPieces j).1 hLs).
    have hT := function_seminorm_triangle W (hPieces j).1 hLs.
    apply: le_trans hT _.
    by rewrite (hPieces j).2; exact: lerD (lexx _) hNs.
  exact: hSeq (index_enum J).
rewrite -eA; apply: le_trans _ hBound.
apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hLA hSum)=> x.
have hPos : 0 <= \sum_j cut (D j) x by apply: sumr_ge0=> i _; exact: positive_piece.
rewrite !ger0_norm ?positive_piece //.
case: (pselect (A x))=> hx; last by rewrite total_scalar_cutoff_off.
have hIn := hCover x hx.
move: hIn=> [j _ hDj].
rewrite (bigD1 j) //= !total_scalar_cutoff_on // lerDl.
by apply: sumr_ge0=> i _; exact: positive_piece.
Qed.

Local Notation values A := [set t : R | exists D, M D /\ D `<=` A /\ t = N D].
Definition menne_3_4_gradient_norm_envelope (A : set X) := sup (values A).
Local Notation S := menne_3_4_gradient_norm_envelope.

Local Lemma envelope_upper A : has_ubound (values A).
Proof.
exists (norm mu f)=> t [D [hD [_ ->]]].
exact: (@gt_7_2_restriction_lp_bound R X mu hm p hp D hD f hf).2.
Qed.

Local Lemma envelope_nonempty A : nonempty (values A).
Proof.
exists (N set0),set0; split; first exact: measure_measurable_empty hm.
by split=> // x.
Qed.

Theorem menne_3_4_gradient_norm_envelope_measurable A : M A -> S A = N A.
Proof.
move=> hA; apply/eqP; rewrite eq_le; apply/andP; split.
- apply: ge_sup (envelope_nonempty A) _ => t [D [hD [hDA ->]]].
  exact: piece_monotone hD hA hDA.
have hVal : values A (N A) by exists A; split=> //; split.
exact (@ub_le_sup R (values A) (envelope_upper A) (N A) hVal).
Qed.

Lemma menne_3_4_gradient_norm_envelope_nonnegative A : 0 <= S A.
Proof.
have h0 : M set0 := measure_measurable_empty hm.
have [hL e] := piece_lp h0.
have hValue : values A (N set0) by exists set0; split=> //; split=> // x.
apply: le_trans _ (ub_le_sup (envelope_upper A) hValue).
by rewrite -e; exact: function_seminorm_nonnegative W _ hL.
Qed.

Lemma menne_3_4_gradient_norm_envelope_monotone A D : A `<=` D -> S A <= S D.
Proof.
move=> hAD.
apply: ge_sup (envelope_nonempty A) _ => t [B [hB [hBA ->]]].
have hVal : values D (N B).
  by exists B; split=> //; split=> //; exact: subset_trans hBA hAD.
exact (@ub_le_sup R (values D) (envelope_upper D) (N B) hVal).
Qed.
End InteriorGradientMeasure.
