(** MK2, Lemma 7.6. Pass the quantitative weak Hessian
    estimate to the actual classical partials on the half ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormDifferentialUP NormClassOneUP FiniteCoordinates EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction RestrictedApproximateTangent MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasureAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality CurrentMapDifferential
  FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevClassicalGradient.
From Menne2013 Require Import QuadraticFieldHigherIntegrability.
From MK2 Require Import AreaScalarClassicalCoordinates AreaClassicalHessianAgreement AreaHessianCoordinateNorms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothHessianQuantitative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation U r := [set x : T | NX (x-(0:T)) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation mu s := (measure_restrict Leb (U s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (U s)).
Local Notation L s p := (total_scalar_lp (mu s) p%:E).
Local Notation N s p := (finite_total_scalar_lp_norm (mu s) p%:E).
Local Notation D := (@current_map_differential R m k).
Local Notation J := [the finType of (('I_m * 'I_k) * 'I_m)%type].
Local Notation d2 w := (fun x : T => \sum_(z : J) `|w z.1.1 z.1.2 z.2 x|).
Local Notation Len H := (fun x : T => NX (@gt_classical_gradient R m H x)).
Local Notation A F i j := (fun x : T => F x (e i) j).

Theorem mk2_7_6_smooth_half_ball_classical_hessian (r p : R)
    (u : X -> Y) (F : X -> H) (w : 'I_m -> 'I_k -> 'I_m -> X -> R) :
  (0 < m)%N -> m%:R < p -> 0 < r ->
  norm_class_all_orders GX GY (U r) u ->
  measure_almost_everywhere (mu r) [set x : T | D (U r) u x=F x] ->
  (forall i j, L r (2:R) (A F i j)) ->
  (forall i j l, L (r/2) p (w i j l) /\
    has_weak_derivative (hU (r/2)) (gt_one_coordinate_multiindex l) (A F i j) (w i j l)) ->
  exists (Du : 'I_k -> X -> Hom X R^o) (Hu : 'I_m -> 'I_k -> X -> Hom X R^o),
    (forall j, norm_class_all_orders GX GS (U r) (fun x => u x j) /\
      is_norm_class_one_field NX NS (U r) (fun x => u x j) (Du j)) /\
    (forall i j x, Du j x (e i)=D (U r) u x (e i) j) /\
    (forall i j, norm_class_all_orders GX GS (U r) (fun x => Du j x (e i)) /\
      is_norm_class_one_field NX NS (U r) (fun x => Du j x (e i)) (Hu i j)) /\
    (forall i j l, L (r/2) p (fun x => Hu i j x (e l))) /\
    (forall i j l, N (r/2) p (fun x => Hu i j x (e l)) <= N (r/2) p (d2 w)) /\
    (forall i j, N (r/2) p (Len (Hu i j)) <= N (r/2) p (d2 w)) /\
    0 <= N (r/2) p (d2 w).
Proof.
move=> hm0 hmP hr hu hAe hF hw.
pose s := r/2.
have hs : 0 < s by rewrite /s divr_gt0 ?ltr0n.
have hsr : s < r by rewrite /s ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have hp : 1 <= p by apply: le_trans _ (ltW hmP); rewrite ler1n; exact hm0.
have hSU : U s `<=` U r by move=> x hx; exact: lt_trans hx hsr.
have hKO : [set x : XT | NX (x-(0:XT)) <= s] `<=` U r by move=> x hx; exact: le_lt_trans hx hsr.
have eMu : measure_restrict (mu r) (U s)=mu s by rewrite measure_restrict_intersection setIidr ?hSU.
have hAg := @measure_restrict_almost_everywhere R T (mu r) (hm r) (U s) _ hAe.
rewrite eMu in hAg.
have [Du [Hu [hDu [hE hHu]]]] := @mk2_7_6_scalar_coordinate_classical_fields R m k (U r) u hu.
have hHH i j : forall l, L s p (fun x : T => Hu i j x (e l)) /\
    measure_almost_everywhere (mu s) [set x : T | Hu i j x (e l)=w i j l x].
  have hF2 := (@gt_ball_lp_restriction R m (0:T) 2 s r _ (ler1n R 2) (ltW hsr) (hF i j)).1.
  have hP := @menne_3_6_quadratic_coordinate_higher_integrability R m (0:T) p s
    (A F i j) (w i j) hm0 hmP hs hF2 (hw i j).
  have hS : measure_almost_everywhere (mu s) [set x : T | A F i j x=Du j x (e i)].
    apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _ hAg)=> x h.
    change (F x (e i) j=Du j x (e i)).
    have hX : D (U r) u x=F x := h.
    by rewrite hE hX.
  exact (@mk2_7_6_classical_hessian_coordinate_agreement R m (0:T) s p (U r)
    (hU r) _ (A F i j) (Hu i j) (w i j) hm0 hmP hs hKO (hHu i j).2 hP hS (hw i j)).2.
pose wC i j l x := Hu i j x (e l).
have [hW [hEntry hRow]] := @mk2_7_6_hessian_coordinate_norms R m k T (mu s) (hm s) p
  wC hp (fun i j l => (hHH i j l).1).
have [hWeak _] := @mk2_7_6_hessian_coordinate_norms R m k T (mu s) (hm s) p
  w hp (fun i j l => (hw i j l).1).
have hAll := @measure_almost_everywhere_countable R T J (mu s) (hm s) setT
  (fun z => [set x : T | wC z.1.1 z.1.2 z.2 x=w z.1.1 z.1.2 z.2 x])
  (finite_set_countable (@finite_finset J setT)) (fun z _ => (hHH z.1.1 z.1.2 z.2).2).
have eN : N s p (d2 wC)=N s p (d2 w).
  rewrite /finite_total_scalar_lp_norm.
  apply: congr1; apply: (@total_scalar_lp_norm_almost_equal R T (mu s) (hm s) p%:E _ _ hW hWeak).
  apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _ hAll)=> x h.
  change ((d2 wC) x=(d2 w) x).
  by apply: eq_bigr=> z _; rewrite (h z Logic.I).
exists Du,Hu; split; first exact hDu.
split; first exact hE.
split; first exact hHu.
split; first by move=> i j l; exact (hHH i j l).1.
rewrite -eN; split; first exact hEntry.
split.
- move=> i j.
  have erow : (Len (Hu i j))=(fun x : T => NX ([ffun l => wC i j l x] : X)) by [].
  by rewrite erow; exact (hRow i j).2.
exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm s) _) hW).
Qed.
End SmoothHessianQuantitative.
