(** Auxiliary facts on the Lebesgue norms of Gilbarg and Trudinger
    (2001), §7.1, p. 145, on balls of finite measure, used in the proof of
    blueprint lemma [lem:decay] of [blueprint/gms_blueprint.tex] for
    Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    Lemma 1, p. 232. The norm of a constant on a set of measure [m] is
    [|c| m]; the norm of [|f - c|] changes by at most [|c - c'| m] when
    [c] is replaced by [c']; and the norm decreases with the domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableTotalBasic FiniteMeasureBoundedNorm TotalScalarLpUP
  TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  LinfinitySequenceEnvelope SummableRealFunctionUP SummableRealArithmetic
  TotalLoneSummability MeasureSubsetIntegral PartialZeroExtension.
From Giusti2003 Require Import JohnNirenbergCellMarkov.
From GT2001 Require Import PotentialLpHolder PotentialMorreyMollification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteMeasureNorms.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT = mass%:E).
Local Notation L f := (total_scalar_lp mu 1%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu 1%:E f).
Local Notation ST := (real_norm_metric_space (scalar_absolute_value_norm R)).

(** Source for [gms_constant_lone]: the integral of a constant over a
    set of finite measure, Gilbarg and Trudinger (2001), §7.1, p. 145;
    auxiliary for blueprint lemma [lem:decay]. *)
Lemma gms_constant_lone (c : R) :
  L (fun _ => c) /\ N (fun _ => c) = `|c| * mass.
Proof.
have hMeas :=
  @measurable_total_constant R X [the topologicalType of ST] mu hm c.
have hInt :=
  @finite_measure_constant_integral R X mu hm mass (real_power `|c| 1)
  hMassE.
have hConst : is_measure_integral mu
    (real_total_integrand (fun _ : X => real_power `|c| 1))
    (real_power `|c| 1 * mass)%:E.
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  by rewrite real_total_integrand_graph.
have [hL hEq] := @gt_scalar_lp_of_power R X mu hm 1 (fun _ => c)
  (real_power `|c| 1 * mass) (lexx _)
  (mulr_ge0 (real_power_nonnegative _ _) hMass) hMeas hConst.
split; first exact: hL.
by rewrite hEq invr1 !real_power_one_exponent // mulr_ge0.
Qed.

(** Source for [gms_lone_absolute]: the norm of [|f|] equals that of
    [f], Gilbarg and Trudinger (2001), §7.1, p. 145; auxiliary for
    blueprint lemma [lem:decay]. *)
Lemma gms_lone_absolute (f : X -> R) :
  L f -> L (fun x => `|f x|) /\ N (fun x => `|f x|) = N f.
Proof.
move=> hf; have ha := total_scalar_lp_absolute hm hf.
split=> //; apply/eqP; rewrite eq_le.
rewrite (finite_total_scalar_lp_norm_order hm ha hf); last first.
  by move=> x; rewrite normr_id.
rewrite (finite_total_scalar_lp_norm_order hm hf ha) // => x.
by rewrite normr_id.
Qed.

(** Source for [gms_lone_recentre]: replacing the constant [c] by [c']
    in [|f - c|] changes the norm by at most [|c - c'| mass]; triangle
    inequality of Gilbarg and Trudinger (2001), §7.1, p. 145; auxiliary for
    blueprint lemma [lem:decay]. *)
Lemma gms_lone_recentre (f : X -> R) (c c' : R) :
  L f ->
  L (fun x => `|f x - c'|) /\
  N (fun x => `|f x - c'|) <= N (fun x => `|f x - c|) + `|c - c'| * mass.
Proof.
move=> hf.
have hsub (d : R) : L (fun x => `|f x - d|).
  have [hC _] := gms_constant_lone (- d).
  have hD := total_scalar_lp_add hm hf hC.
  have hA := total_scalar_lp_absolute hm hD.
  exact: hA.
have [hC hCN] := gms_constant_lone `|c - c'|.
have hS := total_scalar_lp_add hm (hsub c) hC.
have hT := function_seminorm_triangle (finite_total_scalar_lp_norm_laws hm 1%:E)
  (hsub c) hC.
rewrite hCN normr_id in hT.
split; first exact: hsub c'.
apply: le_trans hT.
apply: (finite_total_scalar_lp_norm_order hm (hsub c') hS)=> x.
rewrite normr_id [X in _ <= X]ger0_norm ?addr_ge0 ?normr_ge0 //.
have e : f x - c' = (f x - c) + (c - c') by rewrite addrA subrK.
by rewrite e; exact: ler_normD.
Qed.

(** Source for [gms_lone_constant_gap]: two constants [c] and [c'] with
    [|f - c|] and [|f - c'|] small in norm are close: [|c - c'| mass <=
    N(|f - c|) + N(|f - c'|)]; Gilbarg and Trudinger (2001), §7.1,
    p. 145; auxiliary for blueprint lemma [lem:decay], equation
    [eq:decay:step]. *)
Lemma gms_lone_constant_gap (f : X -> R) (c c' : R) :
  L f ->
  `|c - c'| * mass <= N (fun x => `|f x - c|) + N (fun x => `|f x - c'|).
Proof.
move=> hf.
have hsub (d : R) : L (fun x => `|f x - d|).
  have [hC _] := gms_constant_lone (- d).
  have hD := total_scalar_lp_add hm hf hC.
  have hA := total_scalar_lp_absolute hm hD.
  exact: hA.
have [hC hCN] := gms_constant_lone `|c - c'|.
have hS := total_scalar_lp_add hm (hsub c) (hsub c').
have hT := function_seminorm_triangle (finite_total_scalar_lp_norm_laws hm 1%:E)
  (hsub c) (hsub c').
rewrite normr_id in hCN; rewrite -hCN; apply: le_trans hT.
apply: (finite_total_scalar_lp_norm_order hm hC hS)=> x.
rewrite normr_id [X in _ <= X]ger0_norm ?addr_ge0 ?normr_ge0 //.
have e : (f x - c') - (f x - c) = c - c'.
  by rewrite opprB addrC addrA subrK.
rewrite -e; apply: le_trans (ler_normB _ _) _.
by rewrite addrC.
Qed.

End FiniteMeasureNorms.

Section Chebyshev.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [gms_lone_chebyshev]: Chebyshev's inequality for the
    norm of Gilbarg and Trudinger (2001), §7.1, p. 145, obtained from
    Giusti (2003), Lemma 2.3, p. 59; auxiliary for blueprint lemma
    [lem:aplim]. *)
Lemma gms_lone_chebyshev (g : X -> R) (t : R) :
  0 < t -> (forall x, 0 <= g x) -> total_scalar_lp mu 1%:E g ->
  (mu [set x | (t < g x)%R] <=
    (finite_total_scalar_lp_norm mu 1%:E g / t)%:E)%E.
Proof.
move=> ht hg hL.
have [a ha] := summable_real_absolute hm (total_lone_summable_real hm hL).
have hN := total_lone_norm_from_absolute_integral hm hL.2.1 ha.
have e : (fun x => `|g x|) = g by apply: funext=> x; rewrite ger0_norm.
rewrite e in ha.
have hS : is_measure_subset_integral mu setT (real_total_integrand g) a%:E.
  apply: (measure_integral_graph_equivalent _ ha)=> x z.
  rewrite partial_function_zero_extension_graph.
  split=> [h|]; first by left.
  by case=> [[_ h]|[h _]] //; exfalso; exact: h.
have h := giusti_2_3_cell_chebyshev hm ht (fun x _ => hg x) hS.
rewrite /finite_total_scalar_lp_norm hN /=.
have -> : [set x | (t < g x)%R] = [set x | setT x /\ (t < g x)%R].
  by apply/seteqP; split=> x /=; [move=> h'; split|case].
exact: h.
Qed.

End Chebyshev.
