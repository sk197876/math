(** Giusti (2003), section 10.2, equations (10.23)–(10.24).
    Sum the scalar estimates over the entries of the gradient,
    using its actual Hilbert length and the actual coordinate
    integrals that define its mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals ClassOneWeakHarmonic.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration.
From Giusti2003 Require Import BoundaryUnitScalarMomentDecay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUnitMomentDecay.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation l := m./2.
Local Notation d := l.+2.
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD0 u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*1)) 0%N u F).
Local Notation s := (a^+l.+1*a^+d.+1).
Local Notation radius := (s / (2 * m%:R)).
Local Notation mass t := (t*(2*t)^+n).

Theorem giusti_10_23_unit_gradient_moments :
  exists C0 C1 : R, 0 <= C0 /\ 0 <= C1 /\
  forall (u : X -> Y) (F : X -> H) b, TD0 u F -> I (Q 1) (sq F) b ->
  forall t, 0 < t -> t <= radius ->
  exists (vmean : 'I_m -> 'I_k -> R) b0 b1,
    (forall i j, I (Q t) (coord F i j) (vmean i j*mass t)) /\
    I (Q t) (sq F) b0 /\
    I (Q t) (fun x => \sum_i \sum_j (coord F i j x-vmean i j)^+2) b1 /\
    b0 <= C0*t^+m*b /\ b1 <= C1*t^+m.+2*b.
Proof.
have [S [T [hS [hT hSc]]]] := @giusti_10_23_unit_scalar_moments R n k A M0 c a
  hMC hc ha ha1 hA hRank.
pose M : R := m%:R * k%:R.
have hM0 : 0 <= M by rewrite /M mulr_ge0 ?ler0n.
exists (M*S),(M*T); split; first exact: mulr_ge0 hM0 hS.
split; first exact: mulr_ge0 hM0 hT.
move=> u F b hData hb t ht htR.
have hChoose i j : exists q : R*(R*R),
    I (Q t) (coord F i j) q.1 /\ I (Q t) (fun x => (coord F i j x)^+2) q.2.1 /\
    I (Q t) (fun x => (coord F i j x-q.1/mass t)^+2) q.2.2 /\
    q.2.1 <= S*t^+m*b /\ q.2.2 <= T*t^+m.+2*b.
  have [ai [bi [ci h]]] := @hSc u F b hData hb t ht htR i j.
  by exists (ai,(bi,ci)).
have hChoice i : exists q : 'I_k -> R*(R*R), forall j,
    I (Q t) (coord F i j) (q j).1 /\ I (Q t) (fun x => (coord F i j x)^+2) (q j).2.1 /\
    I (Q t) (fun x => (coord F i j x-(q j).1/mass t)^+2) (q j).2.2 /\
    (q j).2.1 <= S*t^+m*b /\ (q j).2.2 <= T*t^+m.+2*b.
  have [v hv] := choice (hChoose i).
  by exists v.
have [q hq] := choice hChoice.
pose mean i j := (q i j).1/mass t.
pose a0 := \sum_i \sum_j (q i j).2.1.
pose a1 := \sum_i \sum_j (q i j).2.2.
have hMass : 0 < mass t by rewrite mulr_gt0 ?exprn_gt0 ?mulr_gt0 ?ltr0n.
exists mean,a0,a1; split.
- move=> i j; by rewrite /mean divfK ?gt_eqF //; exact: (hq i j).1.
have eSq : sq F = fun x => \sum_i \sum_j (coord F i j x)^+2.
  by apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
split.
- rewrite eSq; apply: (@elliptic_finite_test_integrals_sum R E (mu (Q t)) (hM (Q t)) 'I_m)=> i.
  exact: (@elliptic_finite_test_integrals_sum R E (mu (Q t)) (hM (Q t)) 'I_k _ _
    (fun j => (hq i j).2.1)).
split.
- apply: (@elliptic_finite_test_integrals_sum R E (mu (Q t)) (hM (Q t)) 'I_m)=> i.
  exact: (@elliptic_finite_test_integrals_sum R E (mu (Q t)) (hM (Q t)) 'I_k _ _
    (fun j => (hq i j).2.2.1)).
have eConst x : (\sum_(i : 'I_m) \sum_(j : 'I_k) x)=M*x.
  rewrite !sumr_const !card_ord /M -[x *+ k]mulr_natl -mulr_natl.
  ring.
split.
- have e0 : M*S*t^+m*b=M*(S*t^+m*b) by ring.
  rewrite e0 -eConst; apply: ler_sum=> i _; apply: ler_sum=> j _.
  exact: (hq i j).2.2.2.1.
have e1 : M*T*t^+m.+2*b=M*(T*t^+m.+2*b) by ring.
rewrite e1 -eConst; apply: ler_sum=> i _; apply: ler_sum=> j _.
exact: (hq i j).2.2.2.2.
Qed.
End BoundaryUnitMomentDecay.
