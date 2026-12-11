(** Gilbarg and Trudinger (2001), §7.1 and Lemma 7.2, pp. 146–149.
    Approximate the finite indicator sum by the corresponding
    finite sum of compact continuous functions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal ereal topology ring.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import MeasureUP RadonMeasureUP RealNormUP NormMetric
  TotalScalarLpUP TotalScalarLpNormLaws TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  ScalarLpFiniteSums FunctionLatticeSeminormUP
  CompactSupportFunctionUP CompactSupportFunctionLattice DaniellSpaceEmbedding
  CharacteristicFunctionSealed.
From GT2001 Require Import MollificationFiniteImage MollificationCharacteristicApproximation.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SimpleApproximation.
Variables (R : realType) (X : topologicalType).
Variable mu : set X -> \bar R.
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu).
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation chi A := (@CharacteristicFunction.value R X A).

Theorem gt_7_2_finite_image_compact_continuous_approximation (f : X -> R) e :
  1 <= p -> 0 < e -> L f -> finite_set (f @` setT) ->
  exists v : X -> R, K v /\ L (fun x => v x-f x) /\ N (fun x => v x-f x) < e.
Proof.
move=> hp he hf hFinite.
have [I [a [A [hA hExpand]]]] := @gt_7_1_finite_image_scalar_cells R X mu hm p f hp hf hFinite.
pose d := e/(#|I|.+1%:R).
have hd : 0 < d by rewrite /d divr_gt0 ?ltr0n.
have hChoice i : exists w : X -> R, K w /\ L (fun x => w x-chi (A i) x) /\
  N (fun x => w x-chi (A i) x) < d/`|a i|.
  have [ha [hAi hFin]] := hA i.
  have hda : 0 < d/`|a i| by rewrite divr_gt0 // normr_gt0.
  exact: (@gt_7_2_finite_characteristic_approximation R X mu hm hr p _ (A i) hp hda hAi hFin).
have [w hw] := choice hChoice.
pose V i x := a i*w i x.
pose v x := \sum_i V i x.
have hV i : K (V i).
  have [hW hComp] := (hw i).1.
  split.
  - change (continuous (fun x : X => (a i*w i x : R^o))).
    move=> x; apply: cvgM; first exact: cvg_cst.
    exact: hW x.
  apply: (@compact_support_unary_operation R X (w i) (V i) hComp)=> x hx.
  by rewrite /V hx mulr0.
have hv : K v.
  have -> : v = (fun x => \sum_(i <- enum I) V i x).
    by apply: funext=> x; rewrite /v big_enum.
  exact: (@lattice_finite_sum_member R X K (@compactly_supported_continuous_functions_lattice R X)
    I (enum I) V (@compactly_supported_zero_function R X) (fun i _ => hV i)).
pose b i x := a i*(w i x-chi (A i) x).
have hB i : L (b i) := @total_scalar_lp_scale R X mu hm p%:E (a i) _ (hw i).2.1.
have hSmall i : N (b i) < d.
  rewrite (function_seminorm_scale (finite_total_scalar_lp_norm_laws hm p%:E) (a i) (hw i).2.1).
  have ha0 : 0 < `|a i| by rewrite normr_gt0; exact: (hA i).1.
  have hEst := (hw i).2.2.
  by rewrite ltr_pdivlMr // mulrC in hEst.
pose C := @seq_fset tt I (enum I).
have eqSum (S : Type) (z : I -> S) idx (op : Monoid.com_law idx) :
    \big[op/idx]_(i <- C) z i = \big[op/idx]_i z i.
  rewrite -big_enum.
  apply: perm_big.
  have hPerm := @seq_fset_perm tt I (enum I).
  by rewrite undup_id ?enum_uniq in hPerm.
have hpE : (1%:E <= p%:E)%E by rewrite lee_fin.
have [hSum hBound] := @scalar_lp_finite_sum_bound R X I mu hm p%:E C b hpE (fun i _ => hB i).
have hEq : (fun x => \sum_(i <- C) b i x) = (fun x => v x-f x).
  apply: funext=> x; rewrite eqSum /v hExpand -sumrB.
  by apply: eq_bigr=> i _; rewrite /b /V mulrBr.
rewrite hEq in hSum hBound.
rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm p%:E _ hSum)
  eqSum in hBound.
have hBoundR : N (fun x => v x-f x) <= \sum_i N (b i).
  have hExact : (\sum_i total_scalar_lp_norm mu p%:E (b i))%E =
      (\sum_i N (b i))%:E.
    rewrite -sumEFin; apply: eq_bigr=> i _.
    exact: esym (@finite_total_scalar_lp_norm_exact R X mu hm p%:E _ (hB i)).
  by move: hBound; rewrite hExact lee_fin.
exists v; split=> //; split=> //.
have hSumLe : (\sum_i N (b i)) <= \sum_(i : I) d.
  apply: ler_sum=> i _; exact: ltW (hSmall i).
apply: le_lt_trans (le_trans hBoundR hSumLe) _.
rewrite sumr_const.
have hFrac : #|I|%:R / (#|I|.+1%:R) < (1:R).
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr_nat.
have -> : d*+ #|I| = e*(#|I|%:R/(#|I|.+1%:R)).
  by rewrite -mulr_natr /d; ring.
by rewrite -[e in _ < e]mulr1 (ltr_pM2l he).
Qed.
End SimpleApproximation.
