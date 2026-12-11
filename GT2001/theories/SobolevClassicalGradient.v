(** Gilbarg and Trudinger (2001), (7.22), p. 153, and (7.44),
    p. 164. The Sobolev first derivative family of a class-one field
    gives its classical gradient almost everywhere and in norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanLebesgueDimensions Hom FiniteCoordinates HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormClassOneUP NormDifferentialUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpAlmostEquality TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevSpaces SobolevGradientLength
  SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From GT2001 Require Import SobolevClassicalDerivative SobolevLocalIntegrability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevClassicalGradient.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb (U : set T).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hLeb (U : set T)).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass : 0 <= mass) (hVol : mu setT = mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation D1 := (@sobolev_derivatives R n 1).
Variable u : X -> R^o.
Variable P : X -> Hom X R^o.
Variable D : D1.
Hypothesis hP : is_norm_class_one_field NX NS U u P.
Hypothesis hD : @is_sobolev_derivative_family R n U hU 1%N p u D.
Hypothesis hLp : forall i : 'I_n, L (fun x => P x (ex i)).

Definition gt_classical_gradient (x : X) : X := [ffun i => P x (ex i)].

Theorem gt_7_22_classical_gradient_almost :
  measure_almost_everywhere mu
    [set x : T | gt_first_order_gradient D x = gt_classical_gradient x].
Proof.
have hLocal := @gt_7_22_lp_locally_integrable R n U p mass u hp hMass hVol hD.1.
have hEach (i : 'I_n) : measure_almost_everywhere mu
    [set x : T | (@D ord_max (gt_one_coordinate_multiindex i)) x = P x (ex i)].
  have hDer := @gt_7_22_classical_first_weak_derivative R n U hU u P i hP hLocal
    (@gt_7_22_lp_locally_integrable R n U p mass _ hp hMass hVol (hLp i)).
  have [hW hL] := hD.2 ord_max (gt_one_coordinate_multiindex i).
  exact: (@gt_7_22_weak_derivative_unique_lp R n 1%N U hU hUM p mass
    (gt_one_coordinate_multiindex i) u ((@D ord_max (gt_one_coordinate_multiindex i)))
    (fun x => P x (ex i)) hp hMass hVol hW hDer hL (hLp i)).
pose eqs (i : 'I_n) := [set x : T | (@D ord_max (gt_one_coordinate_multiindex i)) x = P x (ex i)].
have hAll := @measure_almost_everywhere_countable R T [the choiceType of 'I_n] mu hMu
  setT eqs (finite_set_countable (@finite_finset [the finType of 'I_n] setT)) (fun i _ => hEach i).
apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hAll)=> x hx.
apply/ffunP=> i.
by rewrite /gt_first_order_gradient /gt_classical_gradient !ffunE; exact: hx i Logic.I.
Qed.

Theorem gt_7_44_classical_gradient_norm :
  N (fun x => NX (gt_first_order_gradient D x)) =
  N (fun x => NX (gt_classical_gradient x)).
Proof.
have hNormD := @gt_first_order_gradient_length_lp R n U p (ltW hp) D
  (fun i a => (hD.2 i a).2).
have hNormC : L (fun x => NX (gt_classical_gradient x)).
  apply: (@gt_sobolev_gradient_length_lp R T n mu hMu p (ltW hp))=> i.
  have e : (fun x : T => gt_classical_gradient x i) = (fun x : T => P x (ex i)).
    by apply: funext=> x; rewrite /gt_classical_gradient ffunE.
  by rewrite e; exact: hLp.
have hEq : measure_almost_everywhere mu
    [set x : T | NX (gt_first_order_gradient D x) = NX (gt_classical_gradient x)].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ gt_7_22_classical_gradient_almost)=> x e.
  change (gt_first_order_gradient D x = gt_classical_gradient x) in e.
  exact (congr1 NX e).
by rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hMu hNormD hNormC hEq).
Qed.
End SobolevClassicalGradient.
