(** MK2, §6, pp. 21–28. Coordinate derivatives, interior estimates
    and quantitative higher-order regularity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanHomCompositionBound EuclideanHomOperator
  EuclideanCoordinateMetric HomSpaceTopology FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormClassOneUP
  CurrentMapDifferential ContinuousMultilinearSealed PartialFunctionBasic
  RegularityStatement RegularityJetPartials HoStatement HoInteriorBounds
  EuclideanLebesgueDimensions SymmetricForms SymmetricOperatorNorm
  CoveringFamilyUP MetricClosedBalls RealPower HolderConstant EllipticL2 EllipticSystemForms
  FrozenSystemStatements RegularityEquationRestrict RegularityOmegaClasses
  HoLegendre HoTheoremBase HoScaledNormLaws
  Federer5215Final Federer5215Quantitative.
From MK2 Require Import LegendreSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HigherOrderEstimates.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation e := (@coordinate_basis R m).

(** Source for [mk2_6_18_partial]: Definition 6.18, p. 21.
    Enumerate the word in its original order, including the empty word. *)
Definition mk2_6_18_partial (V : set X) (f : X -> Y) p
    (s : {ffun 'I_p -> 'I_m}) :=
  regularity_partial hY V f [seq s j | j <- enum 'I_p].

(** Source for [mk2_6_18_partial_word]: Definition 6.18, pp. 21–22,
    evaluates the p-th derivative on the coordinate vectors in the word. *)
Lemma mk2_6_18_partial_word (V : set X) (f : X -> Y) p
    (s : {ffun 'I_p -> 'I_m}) a :
  norm_class GX GY V f p -> V a ->
  mk2_6_18_partial V f s a =
    @ContinuousMultilinear.evaluation R p X Y NX NY GX GY
      [ffun j => e (s j)] (regularity_jet hY V f p a).
Proof. exact: regularity_partial_word. Qed.

(** Source for [mk2_6_18_partial_nil]: Definition 6.18, p. 22.
    The empty word acts as the identity on the original domain. *)
Lemma mk2_6_18_partial_nil (V : set X) (f : X -> Y)
    (s : {ffun 'I_0 -> 'I_m}) a :
  V a -> mk2_6_18_partial V f s a = f a.
Proof.
move=> ha.
by rewrite /mk2_6_18_partial enum_ord0; exact: ho_partial_nil.
Qed.

(** Source for [mk2_6_24_interior_estimates]: Lemma 6.24, pp. 23–24.
    The two conclusions are the bounds using the L² norm of Dg and
    the supremum of g. *)
Theorem mk2_6_24_interior_estimates (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps Gamma : R, 0 < eps /\ 0 < Gamma /\
  forall (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (b : T)
      (r r' h : R),
    0 < r -> r < r' ->
    (forall x, B b r' x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound (B b r') A delta h ->
    real_power r' delta * h <= eps ->
    norm_class GX GY (U b r') g 1%N ->
    (holder_constant (U b r') (D (U b r') g : T -> TH) delta < +oo)%E ->
    norm_class_zero NX NH (U b r') Om ->
    regularity_weak_equation (U b r') A Om g ->
    (@ho_scaled_norm R T TH NH (D (U b r') g) (B b r) (r' - r) delta <=
      Gamma%:E * ((real_power (r' - r) (m%:R / 2))^-1%:E *
          elliptic_ball_l2_norm b r'
            (partial_function_total (fun x : T => (D (U b r') g x : TH))) +
        (real_power (r' - r) delta)%:E *
          holder_constant (B b r') (Om : T -> TH) delta))%E /\
    (@ho_scaled_norm R T TH NH (D (U b r') g) (B b r) (r' - r) delta <=
      Gamma%:E * ((r' - r)^-1%:E *
          ereal_sup [set (NY (g x))%:E | x in U b r'] +
        @ho_scaled_norm R T TH NH Om (B b r') (r' - r) delta))%E.
Proof.
move=> hm hc hcM hd hd1.
have hcM' := ltW hcM.
have h := @federer_5_2_14_holds_proved R m k hm c M delta hc hcM' hd hd1.
move: h=> [eps0 [Gamma0 [heps hInterior]]].
have [Gamma [hGamma0 hEstimate]] := ho_interior_estimate hInterior hc hcM' hd.
exists (Num.min eps0 (c / 4)), Gamma; split.
  by rewrite lt_min heps /= divr_gt0 ?ltr0n.
split=> // A Om g b r r' h hr hrr' hW.
apply: hEstimate hr hrr' _.
move=> x hx.
exact: (ho_legendre_set_bound hc ((mk2_6_19_ho_legendre_set _ _ _).1 (hW x hx))).
Qed.

(** Source for [mk2_6_25_last_partial_value]: Remarks 6.18 and
    6.25, pp. 21 and 24. Evaluate the preceding gradient in the
    direction of the last coordinate. *)
Lemma mk2_6_25_last_partial_value (V : set X) (f : X -> Y)
    (s : seq 'I_m) (i : 'I_m) x :
  norm_class GX GY V f (size s).+1 -> V x ->
  regularity_partial hY V f (rcons s i) x =
    D V (regularity_partial hY V f s) x (e i).
Proof.
move=> hf hx.
pose g := regularity_partial hY V f s.
have hg : norm_class GX GY V g 1%N.
  by apply: regularity_partial_seq_class; rewrite addn1.
have hWord : regularity_partial hY V f (rcons s i) x =
    regularity_partial hY V g [:: i] x.
  rewrite -(@regularity_partial_cons R m Y _ hY V f s i x hf hx).
  apply: (regularity_partial_perm (k := (size s).+1))=> //.
    by rewrite size_rcons.
  by rewrite perm_rcons.
by rewrite hWord (regularity_partial_first_euclidean i (leqnn 1) hg hx).
Qed.

(** Evaluation at a unit coordinate is bounded by the Hilbert norm.
    The same comparison applies to a difference of two gradients. *)
Lemma mk2_6_25_coordinate_value_le (L : H) (i : 'I_m) :
  NY (L (e i)) <= NH L.
Proof.
apply: le_trans (euclidean_operator_le_hilbert_norm _).
have h := hom_operator_norm_bound hX hY (@coordinate_basisP R m) L (e i).
by move: h; rewrite euclidean_coordinate_unit_norm mulr1.
Qed.

(** Source for [mk2_6_25_last_partial_le]: Remark 6.25, p. 24.
    The value of the last coordinate derivative is bounded by the
    Hilbert length of the differential of the preceding partial. *)
Lemma mk2_6_25_last_partial_le (V : set X) (f : X -> Y)
    (s : seq 'I_m) (i : 'I_m) x :
  norm_class GX GY V f (size s).+1 -> V x ->
  NY (regularity_partial hY V f (rcons s i) x) <=
  NH (D V (regularity_partial hY V f s) x).
Proof.
move=> hf hx.
rewrite (@mk2_6_25_last_partial_value V f s i x hf hx).
exact: mk2_6_25_coordinate_value_le.
Qed.

(** Source for [mk2_6_25_last_partial_sup]: Remark 6.25, p. 24.
    Taking the supremum gives the comparison used before summing
    the interior estimates for the coordinate derivatives. *)
Lemma mk2_6_25_last_partial_sup (V : set X) (K : set T) (f : X -> Y)
    (s : seq 'I_m) (i : 'I_m) :
  norm_class GX GY V f (size s).+1 -> K `<=` V ->
  (ereal_sup [set (NY (regularity_partial hY V f (rcons s i) x))%:E | x in K] <=
   ereal_sup [set (NH (D V (regularity_partial hY V f s) x))%:E | x in K])%E.
Proof.
move=> hf hKV; apply/ereal_supP=> _ [x hx <-].
apply: le_trans (_ : (NH (D V (regularity_partial hY V f s) x))%:E <= _)%E.
  by rewrite lee_fin; exact: mk2_6_25_last_partial_le hf (hKV x hx).
by apply: ereal_sup_ubound; exists x.
Qed.

(** Source for [mk2_6_25_weighted_interior]: Remark 6.25, p. 24.
    Apply the second estimate of 6.24 to the partial indexed by
    rcons s i with its differentiated flux Om. Multiplying by
    tau = r' - r leaves the preceding partial's gradient norm
    with weight one. *)
Theorem mk2_6_25_weighted_interior (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps Gamma : R, 0 < eps /\ 0 < Gamma /\
  forall (A : X -> S_m H R^o 2) (Om : X -> H) (f : X -> Y)
      (s : seq 'I_m) (i : 'I_m) (b : T) (r r' h : R),
    0 < r -> r < r' ->
    (forall x, B b r' x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound (B b r') A delta h ->
    real_power r' delta * h <= eps ->
    let V := U b r' in
    let g := regularity_partial hY V f (rcons s i) in
    norm_class GX GY V f (size s).+2 ->
    (holder_constant V (D V g : T -> TH) delta < +oo)%E ->
    norm_class_zero NX NH V Om ->
    regularity_weak_equation V A Om g ->
    let tau := r' - r in
    (tau%:E * @ho_scaled_norm R T TH NH (D V g) (B b r) tau delta <=
      Gamma%:E * (ereal_sup
        [set (NH (D V (regularity_partial hY V f s) x))%:E | x in V] +
        tau%:E * @ho_scaled_norm R T TH NH Om (B b r') tau delta))%E.
Proof.
move=> hm hc hcM hd hd1.
have [eps [Gamma [heps [hGamma hInterior]]]] :=
  mk2_6_24_interior_estimates hm hc hcM hd hd1.
exists eps, Gamma; split=> //; split=> // A Om f s i b r r' h hr hrr' hW hHol hSmall.
pose V := U b r'.
pose g := regularity_partial hY V f (rcons s i).
move=> /= hf hD hOm hEq.
have hg : norm_class GX GY V g 1%N.
  by apply: regularity_partial_seq_class; rewrite size_rcons addn1.
have [_ hEst] := hInterior A Om g b r r' h hr hrr' hW hHol hSmall hg hD hOm hEq.
pose tau := r' - r.
pose S := ereal_sup [set (NY (g x))%:E | x in V].
pose Q := @ho_scaled_norm R T TH NH Om (B b r') tau delta.
have hTau : 0 < tau by rewrite /tau subr_gt0.
have ht0 : (0 <= tau%:E)%E by rewrite lee_fin; exact: ltW.
have hr' : 0 < r' := lt_trans hr hrr'.
have hVb : V b by rewrite /V /metric_open_ball /= mdistxx.
have hBb : B b r' b by rewrite /metric_closed_ball /= mdistxx; exact: ltW.
have hS0 : (0 <= S)%E.
  apply: le_trans (_ : (NY (g b))%:E <= _)%E.
    by rewrite lee_fin; exact: inner_norm_nonnegative.
  by apply: ereal_sup_ubound; exists b.
have hQ0 : (0 <= Q)%E.
  apply: le_trans (_ : (NH (Om b))%:E <= _)%E.
    by rewrite lee_fin; exact: inner_norm_nonnegative.
  exact: ho_scaled_norm_ge_value hBb.
have hInv0 : (0 <= tau^-1%:E)%E by rewrite lee_fin invr_ge0; exact: ltW.
have hEqScale :
    (tau%:E * (tau^-1%:E * S + Q) = S + tau%:E * Q)%E.
  rewrite ge0_muleDr ?mule_ge0 // muleA -EFinM mulfV ?gt_eqF // mul1e.
  by [].
have hSup := mk2_6_25_last_partial_sup i
  (norm_class_lower (leqnSn (size s).+1) hf) (fun x hx=> hx : V x).
have hGamma0 : (0 <= Gamma%:E)%E by rewrite lee_fin; exact: ltW.
apply: le_trans (lee_wpmul2l ht0 hEst) _.
rewrite -/tau -/S -/Q muleA (muleC tau%:E Gamma%:E) -muleA hEqScale.
exact: (lee_wpmul2l hGamma0 (leeD hSup (lexx _))).
Qed.

(** Source for [mk2_6_29_quantitative_regularity]: Theorem 6.29,
    pp. 27–29. The threshold is chosen before the derivative order.
    [ho_statement] includes the general and the homogeneous bounds
    on the closed half-radius ball. *)
Theorem mk2_6_29_quantitative_regularity : (0 < m)%N -> ho_statement R m k.
Proof. exact: federer_5_2_15_quantitative. Qed.

End HigherOrderEstimates.
