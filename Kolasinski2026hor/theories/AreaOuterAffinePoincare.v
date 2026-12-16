(** MK2, Lemma 7.6. Choose the mean gradient and affine
    comparison on the original Dirichlet ball in the L1 estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanBallVolume
  EuclideanCoordinateMetric EuclideanLebesgueHaar RegularityHomColumns
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm
  TotalLoneSummability TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevGradientLength SobolevLonePassage PoincareMeanCentering.
From GT2001 Require Import PotentialMeanPoincareWeakBallLone.
From Giusti2003 Require Import DirichletGradientAssembly.
From Menne2013 Require Import AffineGradientCoordinates NonnegativeMomentRestriction InteriorCoordinateLpSum.
From MK2 Require Import DirichletGradientLength.
From MK2 Require Import
  AreaAffineMenneMoments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OuterAffinePoincare.
Variables (R : realType) (m k : nat) (r : R).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation U := [set x : T | NX (x-(0:T)) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation e := (@coordinate_basis R m).
Local Notation I f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation mass := (@euclidean_unit_ball_volume R m*r^+m).
Local Notation A F i j := (fun x : X => F x (e i) j).
Local Notation Grad F := (fun x : T => NH (F x)).
Local Notation Err u a b := (fun x : T => NY (u x-(b x+a))).

Theorem mk2_7_6_outer_affine_poincare_lone (u : X -> Y) (F : X -> H) :
  (0 < m)%N -> 0 < r ->
  (forall j, L (2:R) (fun x => u x j)) ->
  (forall i j, L (2:R) (A F i j) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i)
      (fun x => u x j) (A F i j)) ->
  exists (a : Y) (b : H),
    (forall i j, I (A F i j) (b (e i) j*mass)) /\
    (forall j, I (fun x : T => (u x-b x) j) (a j*mass)) /\
    L (1:R) (Grad F) /\ L (1:R) (Err u a b) /\
    N (1:R) (Err u a b) <=
      (2:R)^+m * (2 * m%:R * k%:R) * r * N (1:R) (Grad F).
Proof.
move=> hm0 hr hu hF.
have hMass0 : 0 < mass by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R m).2.
have hMass : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have ez : U=[set x : T | `|x-(0:T)| < r] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite ez euclidean_ball_measure.
have emb f : L (2:R) f -> L (1:R) f := @gt_7_5_finite_mass_lone R T mu hm 2 (ltr1n R 2) mass f (ltW hMass0) hMass.
have [hF2 _] := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm 2
  (ler1n R 2) F (fun q : J => (hF q.1 q.2).1).
have hFN := emb _ hF2.
have hbI i j := @total_lone_summable_real R T mu hm (A F i j) (emb _ (hF i j).1).
have [t ht] := choice (fun q : J => hbI q.1 q.2).
pose b := @giusti_10_61_assemble_gradient R m k (fun i j => t (i,j)/mass).
have hB i j : b (e i) j=t (i,j)/mass by rewrite /b giusti_10_61_assembled_gradientE.
have hIntF i j : I (A F i j) (b (e i) j*mass).
  rewrite hB divfK ?gt_eqF //; exact (ht (i,j)).
pose v x := u x-b x.
pose G x := F x-b.
have [hv0 hG0] := @menne_3_6_affine_gradient_coordinates R m k (0:T) r 2 u F 0 b hm0 hr (ltr1n R 2) hu hF.
have ev j : (fun x : X => (u x-(b x+0)) j)=(fun x : X => v x j).
  by apply: funext=> x; rewrite addr0.
have hP j := @gt_7_45_weak_ball_mean_poincare_lone R m (0:T) r (fun x => v x j)
  (fun i => A G i j) hm0 hr (ltac:(by move: (hv0 j); rewrite ev)) (fun i => ltac:(by move: (hG0 i j); rewrite ev)).
have [z hz] := choice hP.
pose a := [ffun j : 'I_k => z j/mass].
have hIntV j : I (fun x : T => v x j) (a j*mass).
  rewrite /a ffunE divfK ?gt_eqF //; exact (hz j).1.
exists a,b; split; first exact hIntF.
split; first exact hIntV.
split; first exact hFN.
have [hA _] := @mk2_7_6_menne_affine_moments R m k (0:T) r u F a b hm0 hr hu hF.
split; first exact hA.
have hZero : I (fun _ : T => 0) 0.
  have h := @finite_measure_constant_integral R T mu hm mass 0 hMass.
  rewrite mul0r in h; apply: (measure_integral_graph_equivalent _ h)=> x q.
  by rewrite real_total_integrand_graph.
have eqG i j : A G i j = (fun x : T => A F i j x-t (i,j)/mass).
  apply: funext=> x; rewrite /G -[(-b)]scaleN1r hom_addE hom_scaleE !ffunE scaleN1r hB.
  reflexivity.
have hLp i j : L (1:R) (A G i j) /\ N (1:R) (A G i j) <= 2*N (1:R) (A F i j).
  have hf := emb _ (hF i j).1.
  have ef : (fun x : T => A F i j x-0)=A F i j by apply: funext=> x; rewrite subr0.
  have h := @gt_7_45_centered_error R T mu hm mass 1 hMass0 hMass (lexx _) (A F i j) (fun _ => 0)
    (t (i,j)) 0 ltac:(by rewrite ef) (ht (i,j)) hZero.
  have eg : (fun x : T => (A F i j x-t (i,j)/mass)-(0-0/mass))=A G i j.
    by rewrite eqG; apply: funext=> x; rewrite mul0r !subr0.
  by rewrite ef eg in h.
have hEntry i j : N (1:R) (A F i j) <= N (1:R) (Grad F).
  apply: (@finite_total_scalar_lp_norm_order R T mu hm (1:R)%:E _ _ (emb _ (hF i j).1) hFN)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hH (F x))).
  exact (le_trans (@euclidean_coordinate_norm_bound R k j (F x (e i)))
    (@regularity_hom_column_le_norm R m k (F x) i)).
pose Rj j x := (u x-(b x+a)) j.
have hRj j : L (1:R) (Rj j) /\
  N (1:R) (Rj j) <= (2:R)^+m*r*(m%:R*(2*N (1:R) (Grad F))).
  have eR : Rj j=(fun x : T => v x j-z j/mass).
    by apply: funext=> x; rewrite /Rj /v /a !ffunE; ring.
  rewrite eR; split; first exact (hz j).2.1.
  pose G1 x := NX ([ffun i => A G i j x] : X).
  have hN := (hz j).2.2.2.
  have [hAbs hNsum] := @menne_3_6_interior_coordinate_abs_sum R T [the finType of 'I_m] mu hm 1
    (fun i => A G i j) (lexx _) (fun i => (hLp i j).1).
  have hComp : N (1:R) G1 <= N (1:R) (fun x : T => \sum_(i < m) `|A G i j x|).
    apply: (@finite_total_scalar_lp_norm_order R T mu hm (1:R)%:E _ _ (hz j).2.2.1 hAbs)=> x.
    have hPos : 0 <= \sum_(i < m) `|A G i j x| by apply: sumr_ge0=> i _; exact: normr_ge0.
    rewrite (ger0_norm hPos) (ger0_norm (inner_norm_nonnegative hX _)).
    rewrite /G1 -(@inner_norm_topologyE R X _ hX).
    apply: le_trans (EuclideanLebesgueHaar.euclidean_norm_coordinate_sum _) _.
    by apply: ler_sum=> i _; rewrite ffunE.
  have hSum : (\sum_(i < m) N (1:R) (A G i j)) <= m%:R*(2*N (1:R) (Grad F)).
    have eSum : (\sum_(i < m) 2*N (1:R) (Grad F)) = m%:R*(2*N (1:R) (Grad F)).
      rewrite sumr_const card_ord -mulr_natl; ring.
    rewrite -eSum.
    apply: ler_sum=> i _.
    exact (le_trans (hLp i j).2 (ler_wpM2l (ler0n R 2) (hEntry i j))).
  apply: le_trans hN _.
  exact (ler_wpM2l (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ltW hr))
    (le_trans hComp (le_trans hNsum hSum))).
have [hAbs hSum] := @menne_3_6_interior_coordinate_abs_sum R T [the finType of 'I_k] mu hm 1 Rj
  (lexx _) (fun j => (hRj j).1).
have hLe : N (1:R) (Err u a b) <= N (1:R) (fun x : T => \sum_(j < k) `|Rj j x|).
  apply: (@finite_total_scalar_lp_norm_order R T mu hm (1:R)%:E _ _ hA hAbs)=> x.
  have hPos : 0 <= \sum_(j < k) `|Rj j x| by apply: sumr_ge0=> j _; exact: normr_ge0.
  rewrite (ger0_norm hPos) (ger0_norm (inner_norm_nonnegative hY _)).
  rewrite -(@inner_norm_topologyE R Y _ hY).
  exact: EuclideanLebesgueHaar.euclidean_norm_coordinate_sum.
apply: le_trans hLe (le_trans hSum _).
pose C := (2:R)^+m*r*(m%:R*(2*N (1:R) (Grad F))).
have h : (\sum_(j < k) N (1:R) (Rj j)) <= \sum_(j < k) C.
  by apply: ler_sum=> j _; exact (hRj j).2.
have eC : (\sum_(j < k) C) = (2:R)^+m * (2 * m%:R * k%:R) * r * N (1:R) (Grad F).
  rewrite sumr_const card_ord -[C *+ k]mulr_natl /C; ring.
by rewrite eC in h.
Qed.
End OuterAffinePoincare.
