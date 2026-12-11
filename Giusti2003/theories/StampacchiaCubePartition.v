(** Giusti (2003), Theorem 2.14, p. 67.
    The moment of the actual finite cube partition operator is
    the sum of the John–Nirenberg costs on that partition. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction
  RealNormUP NormMetric VectorDaniellHypotheses MeasureIntegralUP
  MeasureIntegralUniqueness MeasureVectorIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RestrictedTotalLone RealPower.
From Giusti2003 Require Import CalderonZygmundCellMeans JohnNirenbergCubes
  JohnNirenbergMeanField JohnNirenbergCubeTail JohnNirenbergCellMeans.
From Giusti2003 Require Import PartitionOscillation PartitionOscillationRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubePartition.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation m := (@giusti_jn_cube_mass R n root).
Variable F : {fset S}.
Local Notation I := [the finType of (@fset_sub_type S F)].
Local Notation cells := (fun i : I => Q (val i)).
Hypothesis hDisj : forall i j x, i \in F -> j \in F -> Q i x -> Q j x -> i = j.

Lemma giusti_jn_cube_partition_disjoint (i j : I) x :
  cells i x -> cells j x -> i = j.
Proof. move=> hi hj; apply: val_inj; exact: (@hDisj (val i) (val j) x (valP i) (valP j) hi hj). Qed.

Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation T := (real_norm_metric_space hN).
Variable u : E -> W.
Hypotheses (hMeas : is_measure_measurable_function Leb (partial_function_total (u : E -> T)))
  (hU : is_measure_summable Leb (real_total_integrand (fun x => N (u x)))).
Variable y : S -> W.
Hypothesis hY : forall s, is_measure_vector_integral Leb
  (partial_function_total (giusti_jn_vector_cutoff (Q s) u : E -> T)) (y s).
Local Notation avg := (@giusti_jn_average R n root W y).
Local Notation osc := (@giusti_jn_oscillation R n root W N u y).
Local Notation cost p := (@giusti_jn_cube_cost R n root W N u y p).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation IntCell s f a := (is_measure_integral (measure_restrict Leb (Q s))
  (real_total_integrand f) a%:E).

Definition giusti_2_14_cube_partition_step :=
  @giusti_partition_step R E I cells (fun i _ => osc (val i) / m (val i)).

Theorem giusti_2_14_cube_partition_moment p :
  0 < p -> Int (fun x => real_power (giusti_2_14_cube_partition_step x) p)
    (\sum_(s <- F) cost p s).
Proof.
move=> hp; rewrite big_seq_fsetE /giusti_2_14_cube_partition_step.
exact: (@giusti_2_14_partition_step_power R E I Leb hLeb cells
  (fun i => (giusti_jn_cube_measure (val i)).1) giusti_jn_cube_partition_disjoint
  (fun i => osc (val i)/m (val i)) (fun i => m (val i)) p hp
  (fun i => (giusti_jn_cube_measure (val i)).2)).
Qed.

Lemma giusti_2_14_cube_oscillation_restricted s :
  IntCell s (fun x => N (u x - avg s)) (osc s).
Proof.
have hI := @giusti_2_3_centered_integral R n root W N hN hSep u hU y hY s.
apply: (restricted_real_integral_cutoff_iff hLeb _ _ (giusti_jn_cube_measure s).1).2.
rewrite -(@giusti_2_14_cell_scalar_cutoff R E (Q s))
  -(@giusti_jn_vector_cutoff_norm R E W N hN (Q s) (fun x => u x - avg s)).
exact: hI.
Qed.

Lemma giusti_2_14_cube_scalar_moment s (f : E -> R) :
  is_measure_summable Leb (real_total_integrand f) ->
  IntCell s f (giusti_calderon_zygmund_integral Leb f (Q s)).
Proof.
move=> hf.
apply: (restricted_real_integral_cutoff_iff hLeb _ _ (giusti_jn_cube_measure s).1).2.
rewrite -(@giusti_2_14_cell_scalar_cutoff R E (Q s)).
exact: (@giusti_2_10_cutoff_integral R E Leb hLeb f hf (Q s) (giusti_jn_cube_measure s).1).
Qed.

Theorem giusti_2_14_cube_partition_strong p q l :
  1 < p -> 1 < q -> p^-1+q^-1 = 1 ->
  Int (fun x => real_power (N (u x)) p) l ->
  \sum_(s <- F) cost p s <= real_power 2 p * l.
Proof.
move=> hp hq hpq hI.
pose pow x := real_power (N (u x)) p.
pose b i := giusti_calderon_zygmund_integral Leb (fun x => N (u x)) (cells i).
pose L i := giusti_calderon_zygmund_integral Leb pow (cells i).
have hP : is_measure_summable Leb (real_total_integrand pow) by exists l.
have hL0 i : 0 <= L i.
  exact: (@giusti_2_10_integral_nonnegative R E Leb hLeb pow hP
    (fun x => real_power_nonnegative _ _) (cells i) (giusti_jn_cube_measure (val i)).1).
have hLocalY i : is_measure_vector_integral (measure_restrict Leb (cells i))
    (partial_function_total (u : E -> T)) (y (val i)).
  exact: (@giusti_2_14_restricted_cell_mean R E W N hN hSep Leb hLeb
    (cells i) (giusti_jn_cube_measure (val i)).1 u (y (val i)) hMeas hU (hY (val i))).
have [d [hD [_ hBound]]] := @giusti_2_14_partition_oscillation_bound R E I Leb hLeb cells
  (fun i => (giusti_jn_cube_measure (val i)).1) giusti_jn_cube_partition_disjoint
  W N hN u (fun i => m (val i)) b L (fun i => y (val i)) p q l hp hq hpq
  (fun i => giusti_jn_cube_mass_positive (val i)) (fun i => (giusti_jn_cube_measure (val i)).2)
  hL0 hLocalY
  (fun i => @giusti_2_14_cube_scalar_moment (val i) (fun x => N (u x)) hU)
  (fun i => @giusti_2_14_cube_scalar_moment (val i) pow hP) hI.
have e : d = fun i => osc (val i).
  apply: funext=> i.
  exact: EFin_inj (measure_integral_unique (hD i) (giusti_2_14_cube_oscillation_restricted (val i))).
rewrite big_seq_fsetE.
by rewrite e in hBound.
Qed.
End CubePartition.
