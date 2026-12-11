(** Federer (1969), 5.2.9, p. 545: the scalar weights
      phi(w_j) and psi(w_j) = beta |w_j|^lambda
    on the unit sphere S^(m-1). They are H^(m-1) measurable and
    |phi(w_j)|, |psi(w_j)| are H^(m-1) summable over S^(m-1) when
    lambda > -1; Federer obtains this from the polar formula and
    3.2.13, p. 251, and here it follows from the coordinate moments
    of 3.2.13. The set of w in S^(m-1) with w_j = 0 is
    H^(m-1) null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  EuclideanCoordinateMetric NormClassOneUP NormClassZeroTopology
  NormClassZeroComposition NormClassZeroScalarProduct NormClassHigherRestriction
  NormClassHigherDerivative NormRegularity RealPower RealPowerSuccessor
  RealExponentialSealed EssentialKernelRadialBounds TopologicalBorel
  MeasureFiniteClosure HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages MeasurableTotalCutoff MeasureIntegralUP
  MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph VectorDaniellPairingMeasurability TotalScalarLpUP
  TotalScalarMeasurability MeasurableRealEmbedding ScalarCountableEmbedding
  EuclideanSphereMeasurable SphereCoordinateMoment KernelSphereVectorIntegral
  HomMonomorphisms PolynomialFunctions HomogeneousPolynomialFunctions
  EuclideanPolynomialSphereNull SphereIntegralRadialSmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereWeightMeasurable.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) k).
Local Notation hH :=
  (@hausdorff_measure_is_measure R (inner_metric_space ip) k).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.
Local Notation Wm := (real_norm_metric_space hNW).

(** Source for [sphere_open_constant_measurable]: Federer 2.3.2,
    p. 73, and 2.10.1, p. 171, supporting 5.2.9, p. 545. A field
    of class 0 on an open set A which is constant off A is H^k
    measurable. *)
Lemma sphere_open_constant_measurable (A : X -> Prop) (g : X -> W) (c : W) :
  norm_class_zero N NW A g -> (forall w, ~ A w -> g w = c) ->
  is_measure_measurable_function H
    (partial_function_total (fun w => (g w : Wm))).
Proof.
move=> hg hc.
have hA : @open T A := @norm_class_zero_domain_open R X W N NW hN A g hg.
constructor.
  rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hH.
move=> O hO; rewrite partial_function_total_preimage.
pose P : set T := [set w | A w /\ O (g w)].
have hP : @open T P.
  rewrite openE=> w [hw hgw].
  have hNearA : nbhs w A by move: hA; rewrite openE; exact: (fun h => h w hw).
  have hNearO : nbhs (g w : Wm) O.
    by move: hO; rewrite openE; exact: (fun h => h (g w) hgw).
  have hCont := @norm_class_zero_continuous_at R X W N NW hN hNW A g w hg hw.
  have hNear : nbhs w [set v : T | O (g v)] := hCont O hNearO.
  exact: filterI hNearA hNear.
have hPMeas := @kernel_sphere_borel_measurable R m k P (open_borel_set hP).
change (measure_measurable H [set w : T | O (g w)]).
case: (pselect (O c))=> hOc.
- have hEq : [set w : T | O (g w)] = P `|` ~` A.
    apply/seteqP; split=> w.
    + move=> hw; case: (pselect (A w))=> hAw; [left; exact: conj hAw hw|].
      by right.
    + by move=> [[_ hw]|hw] //; change (O (g w)); rewrite (hc w hw).
  rewrite hEq; apply: (@measure_measurable_union R X H hH _ _ hPMeas).
  apply: (@kernel_sphere_borel_measurable R m k); apply: closed_borel_set.
  exact: open_closedC.
- have hEq : [set w : T | O (g w)] = P.
    apply/seteqP; split=> w.
    + move=> hw; split=> //; apply: contrapT=> hAw.
      by move: hw; change (O (g w) -> False); rewrite (hc w hAw).
    + by move=> [_ hw].
  by rewrite hEq.
Qed.
End SphereWeightMeasurable.

Section SphereWeight.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip)
  (m-1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Variable j : 'I_m.

(** Source for [sphere_coordinate_weight]: the function
    w |-> zeta(w_j) on S^(m-1) of Federer 5.2.9, p. 545, for
    zeta = phi and zeta = psi; it is set to 0 off S^(m-1) and on the
    H^(m-1) null set where w_j = 0. *)
Definition sphere_coordinate_weight (zeta : R -> R) (w : X) : R :=
  if pselect (S w) then (if w j == 0 then 0 else zeta (w j)) else 0.

(** Source for [sphere_coordinate_nonzero_interior]: the set of
    w with w_j <> 0 is open, supporting Federer 5.2.9, p. 545. *)
Lemma sphere_coordinate_nonzero_interior (a : X) :
  a j != 0 -> norm_domain_interior N (fun w : X => w j != 0) a.
Proof.
move=> ha; exists `|a j|; split; first by rewrite normr_gt0.
move=> h hh; rewrite ffunE; apply/eqP=> he.
have hb := euclidean_coordinate_norm_bound j h.
have hajh : a j = - h j by apply/eqP; rewrite -subr_eq0 opprK he.
by move: hh; rewrite hajh normrN; apply/negP; rewrite -leNgt.
Qed.

(** Source for [sphere_coordinate_weight_measurable]: Federer
    5.2.9, p. 545. If zeta is continuous on R - {0}, then
    w |-> zeta(w_j) on S^(m-1) is H^(m-1) measurable. *)
Lemma sphere_coordinate_weight_measurable (zeta : R -> R) :
  norm_class_zero NR NR (fun s : R^o => s != 0)
    (fun s : R^o => (zeta s : R^o)) ->
  is_measure_measurable_function H
    (partial_function_total (fun w =>
      (sphere_coordinate_weight zeta w : real_line_metric R))).
Proof.
move=> hz.
pose A := fun w : X => is_true (w j != 0).
pose g := fun w : X => (if w j == 0 then 0 else zeta (w j) : R^o).
have hA a : A a -> norm_domain_interior N A a.
  exact: sphere_coordinate_nonzero_interior.
have hCoord := @kernel_sphere_coordinate_class_zero R m A j hA.
have hComp := norm_class_zero_composition hCoord hz.
have hComp' : norm_class_zero N NR A (fun w : X => (zeta (w j) : R^o)).
  apply: (norm_class_zero_open_restriction _ hA hComp)=> w hw; by split.
have hg : norm_class_zero N NR A g.
  apply: (norm_class_zero_domain_agreement _ hComp')=> w hw.
  by rewrite /g (negbTE hw).
have hgOff w : ~ A w -> g w = 0.
  by move=> hw; rewrite /g; move/negP: hw; rewrite negbK=> ->.
have hMeas := @sphere_open_constant_measurable R m (m-1) R^o NR hNR A g 0 hg
  hgOff.
have hReal := @total_scalar_real_measurable R X H hH g hMeas.
have hCut := @measurable_total_cutoff R X (real_line_metric R) H hH S
  (g : X -> real_line_metric R) 0
  (@euclidean_norm_sphere_hausdorff_measurable R m (m-1) 1) hReal.
exact: hCut.
Qed.

(** Source for [sphere_coordinate_moment_total]: Federer 3.2.13,
    p. 251. For t > -1 the function equal to |w_j|^t on S^(m-1) and
    0 off S^(m-1) is H^(m-1) summable. *)
Lemma sphere_coordinate_moment_total (t : R) : -1 < t ->
  summable_real_functions H
    (fun w : X => if pselect (S w) then real_power `|w j| t else 0).
Proof.
move=> ht.
have hm : (0 < m)%N by case: m j=> [[]|].
have hMoment := @hausdorff_unit_sphere_coordinate_moment R m hm j t ht.
pose g := fun w : X => if pselect (S w) then real_power `|w j| t else 0.
have hOn : forall w, S w -> g w = real_power `|w j| t.
  by move=> w hw; rewrite /g; case: pselect.
have hOff : forall w, ~ S w -> g w = 0.
  by move=> w hw; rewrite /g; case: pselect.
have hT := (@real_subset_integral_total R X H S
  (fun w : X => real_power `|w j| t) g _ hOn hOff).1 hMoment.
by eexists; exact: hT.
Qed.

(** Source for [sphere_coordinate_weight_summable]: Federer 5.2.9,
    p. 545. If |zeta(s)| <= a |s|^t1 + b |s|^t2 + c |s|^t3 for s <> 0,
    with a, b, c >= 0 and t1, t2, t3 > -1, then |zeta(w_j)| is
    H^(m-1) summable over S^(m-1). *)
Lemma sphere_coordinate_weight_summable (zeta : R -> R) (a b c t1 t2 t3 : R) :
  norm_class_zero NR NR (fun s : R^o => s != 0)
    (fun s : R^o => (zeta s : R^o)) ->
  0 <= a -> 0 <= b -> 0 <= c -> -1 < t1 -> -1 < t2 -> -1 < t3 ->
  (forall s, s != 0 -> `|zeta s| <=
    a * real_power `|s| t1 + b * real_power `|s| t2 + c * real_power `|s| t3) ->
  summable_real_functions H (fun w => `|sphere_coordinate_weight zeta w|).
Proof.
move=> hz ha hb hc ht1 ht2 ht3 hBound.
pose p t := fun w : X => if pselect (S w) then real_power `|w j| t else 0.
have [i1 hi1] := sphere_coordinate_moment_total ht1.
have [i2 hi2] := sphere_coordinate_moment_total ht2.
have [i3 hi3] := sphere_coordinate_moment_total ht3.
have hs1 := real_total_integral_scale hH a hi1.
have hs2 := real_total_integral_scale hH b hi2.
have hs3 := real_total_integral_scale hH c hi3.
have hG := real_total_integral_add hH (real_total_integral_add hH hs1 hs2) hs3.
have hMeas := sphere_coordinate_weight_measurable hz.
have hAbs : is_measure_measurable_function H
    (real_total_integrand (fun w => `|sphere_coordinate_weight zeta w|)).
  apply: (@scalar_real_integrand_measurable R X H hH).
  apply: (@total_scalar_continuous_operation R X H hH _
    (fun y : real_line_metric R => `|y|)).
    change (continuous (fun y : R^o => (`|y| : R^o))).
    exact: norm_continuous.
  exact: (@real_total_scalar_measurable R X H hH _ hMeas).
have hDom : forall w, `| `|sphere_coordinate_weight zeta w| | <=
    a * p t1 w + b * p t2 w + c * p t3 w.
  move=> w; rewrite normr_id /sphere_coordinate_weight /p.
  case: pselect=> hw; last by rewrite normr0 !mulr0 !addr0.
  case: eqP=> hwj.
  - rewrite normr0; apply: addr_ge0; [apply: addr_ge0|];
      by apply: mulr_ge0=> //; exact: real_power_nonnegative.
  - by apply: hBound; apply/eqP.
have [v [hv _]] := real_total_dominated_integral hH hAbs hG hDom.
by exists v.
Qed.
End SphereWeight.
