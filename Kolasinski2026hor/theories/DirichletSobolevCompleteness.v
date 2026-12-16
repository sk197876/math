(** MK2, Lemma 6.11, p. 19. Completeness used in the
    closed part of the method of continuity. Each coordinate
    converges in Lp. Weak derivative identities and zero trace
    pass to their limits. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions NormDifferentialUP
  MetricSequentialCompleteness CompleteMetricUP RealErrorOrderLimit ExtendedRealOrderLimit
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction TotalScalarLpUP
  TotalScalarLpLattice TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP SymmetricMultiIndices.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevLocalIntegrability SobolevLpComplete
  SobolevLpWeakClosure SobolevTraceGradientApproximation SobolevFirstOrderCoordinateTrace.
From GT2001 Require Import SobolevZeroTraceLimit SobolevNormQuotient.
From MK2 Require Import DirichletSobolevSpace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletSobolevCompleteness.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set E)).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation Ix0 j := (inl j : J).
Local Notation Ix1 i j := (inr (inl (i,j)) : J).
Local Notation Ix2 i l j := (inr (inr (i,l,j)) : J).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Tr := (@in_zero_trace_sobolev_space R m U hU 1%N p).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp hMass0 hMass).
Local Notation W := (subspace_space S).
Local Notation val := (@subspace_val R V S).
Local Notation ws := (@mk2_6_11_sobolev_representative_norm R m k U hU p mass hp hMass0 hMass).
Local Notation hws := (@mk2_6_11_sobolev_representative_norm_laws R m k U hU p mass hp hMass0 hMass).
Local Notation hSpace := (@mk2_6_11_sobolev_space_norm_laws R m k U hU p mass hp hMass0 hMass).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem mk2_6_11_dirichlet_sobolev_space_complete :
  is_complete_metric_space (real_norm_metric_space hSpace).
Proof.
apply: (@gt_7_5_quotient_norm_complete R W ws hws)=> v hC.
pose f q i := val (v i) q.
have hv i : @mk2_6_11_sobolev_coordinates R m k U hU p (val (v i)) := subspace_valP (v i).
have hL q i : L (f q i) := dirichlet_coordinate_lp (hv i) q.
have hN := @finite_total_scalar_lp_norm_laws R E mu hm p%:E.
have hOne (w : W) q : N (val w q) <= ws w.
  rewrite /mk2_6_11_sobolev_representative_norm (bigD1 q) //= lerDl.
  apply: sumr_ge0=> r _.
  exact: (@function_seminorm_nonnegative R E L N hN _ (dirichlet_coordinate_lp (subspace_valP w) r)).
have hCq q eps : 0 < eps -> exists j, forall i l,
    (j <= i)%N -> (j <= l)%N -> N (fun x => f q i x-f q l x) < eps.
  move=> he; have [j hj] := hC eps he.
  exists j=> i l hi hl.
  have h := le_lt_trans (hOne (v i-v l) q) (hj i l hi hl).
  by move: h; rewrite linearB.
have hEach q := @gt_7_5_total_scalar_lp_complete R E mu hm p (ltW hp) (f q) (hL q) (@hCq q).
have [w hw] := choice hEach.
have hLoc q : @locally_integrable R m U (w q) :=
  @gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass (hw q).1.
have hLocLimit q : @locally_lone_converges R m U (f q) (w q).
  apply: (@gt_7_4_finite_lp_local_lone_limit R m U p mass hp hMass0 hMass (f q) (w q)).
  - move=> i; exact: (@total_scalar_lp_subtract R E mu hm p%:E _ _ (hL q i) (hw q).1).
  exact: (hw q).2.
have hWeak i q r : (forall j, Weak i (f q j) (f r j)) -> Weak i (w q) (w r).
  exact: (@gt_7_4_weak_derivative_of_local_lone_limit R m U hU 1%N
    (gt_one_coordinate_multiindex i) (w q) (w r) (f q) (f r) (hLoc q) (hLoc r) (hLocLimit q) (hLocLimit r)).
have hF i j : Weak i (w (Ix0 j)) (w (Ix1 i j)) :=
  @hWeak i (Ix0 j) (Ix1 i j) (fun l => dirichlet_coordinate_first (hv l) i j).
have hH i l j : Weak i (w (Ix1 l j)) (w (Ix2 i l j)) :=
  @hWeak i (Ix1 l j) (Ix2 i l j) (fun u => dirichlet_coordinate_second (hv u) i l j).
have hTrace j : Tr (w (Ix0 j)).
  pose A u := @gt_7_22_first_order_coordinate_family R m (f (Ix0 j) u) (fun i => f (Ix1 i j) u).
  pose B := @gt_7_22_first_order_coordinate_family R m (w (Ix0 j)) (fun i => w (Ix1 i j)).
  have hFam := @gt_7_22_first_order_coordinate_familyW R m U hU hUM p mass.
  have hA u := hFam _ _ hp hMass0 hMass (hL (Ix0 j) u)
    (fun i => conj (dirichlet_coordinate_first (hv u) i j) (hL (Ix1 i j) u)).
  have hB := hFam _ _ hp hMass0 hMass (hw (Ix0 j)).1 (fun i => conj (hF i j) (hw (Ix1 i j)).1).
  apply: (@gt_7_5_zero_trace_of_sobolev_component_limit R m 1%N U hU hUM p mass hp hMass0 hMass
    (f (Ix0 j)) A (w (Ix0 j)) B hA (fun u => dirichlet_coordinate_trace (hv u) j) hB).
  move=> [[|[|i]] hi] a //=.
  - exact: (hw (Ix0 j)).2.
  exact: (hw (Ix1 (gt_7_22_index_coordinate a) j)).2.
have hMem : S (w : V).
  constructor; [by move=> q; exact: (hw q).1|exact: hF|exact: hH|exact: hTrace].
pose W0 := @subspace_lift R V S w hMem.
exists W0=> eps he.
pose d := eps/(#|J|%:R+1).
have hd : 0 < d by rewrite /d divr_gt0 // ltr_pwDl ?ler0n.
have [j hj] := choice (fun q => (hw q).2.2 d%:E ltac:(by rewrite lte_fin)).
exists (\max_(q : J) j q)%N=> i hi.
rewrite /mk2_6_11_sobolev_representative_norm.
have hError q : N (val (v i-W0) q) <= d.
  have hq : (j q <= i)%N := leq_trans (leq_bigmax q) hi.
  have hh := hj q i hq.
  rewrite lte_fin in hh.
  change (N (fun x => f q i x-w q x) <= d).
  exact: ltW hh.
have hSum : (\sum_(q : J) N (val (v i-W0) q)) <= \sum_(q : J) d.
  by apply: ler_sum=> q _; exact: hError.
apply: le_lt_trans hSum _.
have hDen : 0 < (#|J|%:R+1 : R) by rewrite addrC ltr_pwDl ?ltr01 ?ler0n.
rewrite sumr_const -[d *+ _]mulr_natr (mulrC d) /d mulrA (ltr_pdivrMr _ _ hDen).
by rewrite mulrDr mulr1 [(#|J|%:R : R)*eps]mulrC ltrDl.
Qed.
End DirichletSobolevCompleteness.
