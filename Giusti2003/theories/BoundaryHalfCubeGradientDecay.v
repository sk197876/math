(** Giusti (2003), section 10.2, Theorem 10.7, p. 357.
    The half-cube homothety gives (10.28) at radius r, and
    transports the centred estimate (10.24) with the same
    mean and the exact Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration BoundaryHalfCubeDilation.
From Giusti2003 Require Import BoundaryUnitAllRadii BoundaryScaledHomogeneousTrace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeGradientDecay.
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
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD r u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*r)) 0%N u F).
Local Notation mass t := (t*(2*t)^+n).

Theorem giusti_10_28_half_cube_gradient_decay :
  exists C0 C1 : R, 0 <= C0 /\ 0 <= C1 /\
  forall r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F : X -> H) b, TD r u F -> I (Q r) (sq F) b ->
  exists (vmean : 'I_m -> 'I_k -> R) b0 b1,
    (forall i j, I (Q t) (coord F i j) (vmean i j*mass t)) /\
    I (Q t) (sq F) b0 /\
    I (Q t) (fun x => \sum_i \sum_j (coord F i j x-vmean i j)^+2) b1 /\
    b0 <= C0*(t/r)^+m*b /\ b1 <= C1*(t/r)^+m.+2*b.
Proof.
have [S [T [hS [hT hUnit]]]] := @giusti_10_7_unit_gradient_all_radii R n k A M0 c a
  hMC hc ha ha1 hA hRank.
exists S,T; split=> //; split=> // r t hr ht htr u F b hData hb.
pose p x : X := r*:x.
pose q x : X := r^-1*:x.
have hqp : cancel q p by move=> x; rewrite /q /p scalerA mulfV ?gt_eqF // scale1r.
pose v x := r^-1*:u (p x).
pose F0 x := F (p x).
pose w := t/r.
have hw : 0 < w by rewrite /w divr_gt0.
have hw1 : w <= 1 by rewrite /w ler_pdivrMr // mul1r.
have eR : r*w=t by rewrite /w [t*r^-1]mulrC mulrA mulfV ?gt_eqF // mul1r.
have [hData0 hB0] := @giusti_10_7_normalize_homogeneous_trace R n k A a r hr u F b hData hb.
have [vmean [b0 [b1 [hMean [hQ0 [hQ1 [hLe0 hLe1]]]]]]] :=
  @hUnit v F0 ((r^-1)^+m*b) hData0 hB0 w hw hw1.
have hI f d0 : I (Q w) (fun x => f (p x)) d0 -> I (Q t) f (r^+m*d0).
  move=> hd0.
  have h := @giusti_10_7_half_cube_dilation_integral R n r hr w (fun x => f (p x)) d0 hd0.
  rewrite eR in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph (hqp x).
have heMass : r^+m*mass w=mass t.
  have e : 2*(r*w)=r*(2*w) by ring.
  rewrite exprS -eR e [((r*(2*w))^+n)]exprMn.
  ring.
exists vmean,(r^+m*b0),(r^+m*b1); split.
- move=> i j; have h := @hI (coord F i j) _ (hMean i j).
  by rewrite [r^+m*(_*mass w)]mulrCA heMass in h.
split; first exact: (@hI (sq F) b0 hQ0).
split; first exact: (@hI (fun x => \sum_i \sum_j (coord F i j x-vmean i j)^+2) b1 hQ1).
have hR : 0 <= r^+m := exprn_ge0 _ (ltW hr).
have hK s d0 : r^+m*(s*((r^-1)^+m*d0))=s*d0.
  have e : r^+m*(r^-1)^+m = 1 by rewrite -exprMn mulfV ?gt_eqF // expr1n.
  transitivity (s*(r^+m*(r^-1)^+m)*d0); first ring.
  by rewrite e mulr1.
split.
- by move: (@ler_wpM2l R _ hR _ _ hLe0); rewrite hK.
by move: (@ler_wpM2l R _ hR _ _ hLe1); rewrite hK.
Qed.
End BoundaryHalfCubeGradientDecay.
