(** Menne (2013), Lemma 3.6, p. 725. Assemble uniform
    difference-quotient bounds on finite interior covers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm TotalScalarLpNormLaws
  TotalScalarCutoff FunctionLatticeSeminormUP LinfinitySequenceEnvelope MeasurableFunctionUP MeasurableAlmostModification MeasureAlmostEquality
  MeasureLpAlmostEquality TotalScalarLpAlmostEquality RealNormUP NormMetric PartialFunctionBasic.
From GT2001 Require Import MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorLpCoverAssembly.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation M A := (measure_measurable mu A).
Local Notation L gamma := (total_scalar_lp gamma p%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma p%:E).
Local Notation W := (@finite_total_scalar_lp_norm_laws R T mu hm p%:E).

Lemma menne_3_6_lp_assemble_finite_cover (J : finType) (D : J -> set T) (f : T -> R) :
  @is_measure_measurable_function R T (real_norm_metric_space (scalar_absolute_value_norm R)) mu (total_scalar_function f) ->
  (forall j, M (D j)) ->
  measure_almost_everywhere mu (\bigcup_j D j) ->
  (forall j, L (measure_restrict mu (D j)) f) ->
  L mu f /\ N mu f <= \sum_j N (measure_restrict mu (D j)) f.
Proof.
move=> hf hD hCov hLocal.
pose c j := total_scalar_cutoff (D j) f.
have hPiece j := @gt_7_2_zero_extension_lp_isometry R T mu hm p hp (D j) (hD j) f (hLocal j).
have hAbs j : L mu (fun x => `|c j x|).
  exact: (@total_scalar_lp_absolute R T mu hm p%:E _ (hPiece j).1).
have hNorm j : N mu (fun x => `|c j x|) = N (measure_restrict mu (D j)) f.
  rewrite -(hPiece j).2; apply/eqP; rewrite eq_le; apply/andP; split.
  - apply: (@finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ (hAbs j) (hPiece j).1).
    by move=> x; rewrite normr_id.
  apply: (@finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ (hPiece j).1 (hAbs j)).
  by move=> x; rewrite normr_id.
pose g x := \sum_j `|c j x|.
have [hG hNG] : L mu g /\ N mu g <= \sum_j N (measure_restrict mu (D j)) f.
  have hSeq (s : seq J) : L mu (fun x => \sum_(j <- s) `|c j x|) /\
      N mu (fun x => \sum_(j <- s) `|c j x|) <= \sum_(j <- s) N (measure_restrict mu (D j)) f.
    elim: s=> [|j s [hLs hNs]].
    - have e : (fun x : T => \sum_(j <- [::]) `|c j x|) = (fun _=>0).
        by apply: funext=> x; rewrite big_nil.
      have hpE : (1 <= p%:E)%E by rewrite lee_fin.
      rewrite e big_nil; split; first exact: (@total_scalar_lp_zero R T mu hm p%:E hpE).
      by rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_zero R T mu hm p%:E hpE).
    have e : (fun x => \sum_(i <- j::s) `|c i x|) =
        (fun x => `|c j x|+\sum_(i <- s) `|c i x|) by apply: funext=> x; rewrite big_cons.
    rewrite e big_cons; split; first exact: (@total_scalar_lp_add R T mu hm p%:E _ _ (hAbs j) hLs).
    apply: le_trans (function_seminorm_triangle W (hAbs j) hLs) _.
    by rewrite hNorm; exact: lerD (lexx _) hNs.
  exact: hSeq (index_enum J).
have hPos x : 0 <= g x by apply: sumr_ge0=> i _; exact: normr_ge0.
have hB x : (\bigcup_j D j) x -> `|f x| <= g x.
  move=> [j _ hj].
  rewrite /g (bigD1 j) //= /c total_scalar_cutoff_on // lerDl.
  by apply: sumr_ge0=> i _; exact: normr_ge0.
pose F := total_scalar_cutoff (\bigcup_j D j) f.
have hPoint : measure_almost_everywhere mu [set x | F x=f x].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hCov)=> x hx.
  change (F x=f x).
  by rewrite /F total_scalar_cutoff_on.
have hEq : measure_almost_equal mu (total_scalar_function F) (total_scalar_function f).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hPoint)=> x hx.
  by exists (F x); split=> //; rewrite hx.
have hFm : @is_measure_measurable_function R T (real_norm_metric_space (scalar_absolute_value_norm R)) mu (total_scalar_function F).
  apply: (measurable_function_almost_equal hm hf).
  exact: (measure_almost_equal_sym hEq).
have hDom x : `|F x| <= `|g x|.
  rewrite (ger0_norm (hPos x)); case: (pselect ((\bigcup_j D j) x))=> hx.
  - by rewrite /F total_scalar_cutoff_on //; exact: hB.
  by rewrite /F total_scalar_cutoff_off ?normr0.
have hFL := @total_scalar_lp_domination R T mu hm p%:E g F hG hFm hDom.
have hFN := @finite_total_scalar_lp_norm_order R T mu hm p%:E F g hFL hG hDom.
have hLf := (@total_scalar_lp_finite_equivalence R T mu hm p f).2
  (@measure_lp_function_almost_equal R T R^o (fun z : R^o => `|z|)
    (scalar_absolute_value_norm R) mu hm p _ _
    ((@total_scalar_lp_finite_equivalence R T mu hm p F).1 hFL) hEq).
have heq : N mu f=N mu F.
  rewrite /finite_total_scalar_lp_norm.
  by rewrite (@total_scalar_lp_norm_almost_equal R T mu hm p%:E F f hFL hLf hPoint).
split; first exact hLf.
by rewrite heq; exact: le_trans hFN hNG.
Qed.
End InteriorLpCoverAssembly.
