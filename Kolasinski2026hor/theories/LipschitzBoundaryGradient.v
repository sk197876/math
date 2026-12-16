(** MK2, Lemma 7.6. Construct the weak gradient of the Lipschitz
    boundary data using the actual classical differential almost
    everywhere and retain the factor sqrt(m) in its Hilbert norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume EuclideanCoordinateMetric
  FiniteCoordinates FieldCoordinateFunctional EllipticCoordinateEnergy RegularityHomColumns
  Hom InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology HilbertFormCompactness RealNormUP
  LipschitzUP Rademacher NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormDifferentialDirectional NormDifferentialLipschitzBound MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP SubspaceCarrier.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevLipschitzProduct
  PotentialMorreyMollification WeakDerivative.
From Giusti2003 Require Import SquareIntegrablePairing.
From MK2 Require Import DirichletGradientFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation V := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Variables (a : T) (r : R).
Local Notation B := [set x : T | NX (x-a) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation S := (@giusti_ltwo_subspace R T mu hm).
Local Notation A := (GRing.Lmodule.clone R (T->R^o) _).
Local Notation value := (@subspace_val R A S).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Grad := (@mk2_7_6_gradient_field R m k T mu hm).

Theorem mk2_7_6_lipschitz_boundary_gradient (g : X -> Y) (lambda : R) :
  (0 < m)%N -> 0 < r -> 0 <= lambda ->
  (forall x y, NY (g x-g y) <= lambda*NX (x-y)) ->
  exists Dg : {ffun I -> subspace_space S},
    (forall j, L (fun x => g x j)) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => g x ij.2) (value (Dg ij))) /\
    measure_almost_everywhere mu [set x |
      has_norm_differential NX NY setT g x (Grad Dg x) /\ NH (Grad Dg x) <= Num.sqrt m%:R*lambda].
Proof.
move=> hn hr hl hLip.
have hMeas := @gt_ball_lebesgue_measurable R m a r.
pose mass := @euclidean_unit_ball_volume R m * r^+m.
have hm0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hmE : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have he : B = [set z : T | `|z-a| < r] by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite he; exact: euclidean_ball_measure.
pose K := NY (g a)+lambda*r.
have hK : 0 <= K := addr_ge0 (inner_norm_nonnegative hY _) (mulr_ge0 hl (ltW hr)).
have hVal j x : B x -> `|g x j| <= K.
  move=> hx; apply: le_trans (@euclidean_coordinate_norm_bound R k j (g x)) _.
  have h := @inner_norm_triangle R Y (@euclidean_inner_product R k) hY (g x-g a) (g a).
  rewrite subrK in h; apply: le_trans h _.
  rewrite /K [NY (g a)+_]addrC.
  exact: lerD (le_trans (hLip x a) (@ler_wpM2l R lambda hl _ _ (ltW hx))) (lexx _).
have hLipj j x y : `|g x j-g y j| <= lambda*NX (x-y).
  have h := @euclidean_coordinate_norm_bound R k j (g x-g y).
  by rewrite !ffunE in h; exact: le_trans h (hLip x y).
have [f hf] := choice (fun ij : I =>
  @gt_7_3_lipschitz_classical_first_weak_derivative R m B hU hMeas ij.1 (fun x=>g x ij.2)
    2 mass K lambda (ltr1n R 2) hm0 hmE hK hl (hVal ij.2) (fun x y _ _=>hLipj ij.2 x y)).
pose Dg := [ffun i => @subspace_lift R A S (f i) (hf i).2.1].
have hDg i : value (Dg i) = f i by rewrite /Dg ffunE subspace_liftE.
exists Dg; split.
- move=> j; pose i : 'I_m := Ordinal hn.
  exact: (hf (i,j)).1.
split; first by move=> i; rewrite hDg; exact: (hf i).2.2.2.2.
have hMetric : @is_metric_lipschitz R T V setT g.
  exists (1+lambda); split; first by rewrite ltr_pwDl.
  split; first exact: addr_ge0 ler01 hl.
  move=> x y _ _; rewrite !inner_metric_distanceE.
  exact: le_trans (hLip x y) (@ler_wpM2r R _ (inner_norm_nonnegative hX _) _ _ (ler_wpDl ler01 (lexx _))).
have hRad := @federer_3_1_6 R m k g hMetric.
have hRd := @measure_restrict_almost_everywhere R T Leb hLeb B _ hRad.
have hBoth := @measure_almost_everywhere_and R T mu hm _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb B) hRd.
pose P (ij : I) := [set x : T | B x /\ exists D : Hom X R^o,
  has_norm_differential NX NS B (fun z => g z ij.2) x D /\ f ij x=D (e ij.1)].
have hCoord := @measure_almost_everywhere_countable R T I mu hm setT P
  (countableP _) (fun i _ => (hf i).2.2.2.1).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
  (@measure_almost_everywhere_and R T mu hm _ _ hBoth hCoord))=> x [[hx [D hD]] hC].
have hEntry i j : Grad Dg x (e i) j = D (e i) j.
  have [_ [E [hE hEq]]] := hC (i,j) Logic.I.
  pose Pj := @field_coordinate_functional R k j.
  have hPj : norm_bounded_linear NY NS Pj.
    exists 1; split; first exact: ler01.
    by move=> v; rewrite mul1r; exact: euclidean_coordinate_norm_bound.
  have hD' := @norm_differential_restrict R X Y NX NY setT B g x D
    (fun _ _=>Logic.I) (@hU x hx) hD.
  have hDj := norm_differential_postcompose GX hD' hPj.
  have hUniq := @norm_differential_unique R X R^o NX NS GX GS B (fun z=>g z j) x E (hom_comp Pj D) hE hDj.
  by rewrite mk2_7_6_gradient_field_entry hDg hEq hUniq hom_compE.
have eD : Grad Dg x=D.
  rewrite [LHS]elliptic_coordinate_hom_expansion [RHS]elliptic_coordinate_hom_expansion.
  by apply: eq_bigr=> [[i j]] _; rewrite hEntry.
change (has_norm_differential NX NY setT g x (Grad Dg x) /\
  NH (Grad Dg x) <= Num.sqrt m%:R*lambda).
rewrite eD; split; first exact hD.
have hN v := @norm_differential_global_lipschitz_bound R X Y NX NY GX GY g x D lambda hD hLip v.
have hN0 : 0 <= NH D := inner_norm_nonnegative hH D.
have hM0 : (0 <= m%:R :> R) := ler0n R m.
have hB0 : 0 <= Num.sqrt m%:R*lambda := mulr_ge0 (sqrtr_ge0 _) hl.
have hSquare : (NH D)^+2 <= (Num.sqrt m%:R*lambda)^+2.
  rewrite (@regularity_hom_norm_square_columns R m k D) exprMn (sqr_sqrtr hM0).
  have hSum : (\sum_(i < m) (NY (D (e i)))^+2) <= \sum_(i < m) lambda^+2.
    by apply: ler_sum=> i _; have h := hN (e i);
       rewrite euclidean_coordinate_unit_norm mulr1 in h;
       rewrite (@ler_pXn2r R 2 _ _ _ (inner_norm_nonnegative hY _) hl).
  rewrite sumr_const card_ord -mulr_natr mulrC in hSum.
  exact hSum.
by move: hSquare; rewrite (@ler_pXn2r R 2 _ _ _ hN0 hB0).
Qed.
End BoundaryGradient.
