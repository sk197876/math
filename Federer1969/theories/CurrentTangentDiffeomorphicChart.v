(** Federer (1969), 4.3.17(1), p. 457. A global class-one
    bi-Lipschitz diffeomorphism composed with an injective affine
    parameterization has the actual composite chart derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
From Federer Require Import Hom Bilinear AffineMaps EuclideanAffineSmooth
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates RealNormUP
  NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormRegularityOperations NormDiffeomorphismUP NormDifferentialChain
  NormDifferentialArithmetic NormDifferentialLinear NormDifferentialEnlarge
  NormFiniteLinearBound NormLinearLeftInverseBound NormClassZeroTopology
  NormLocalLipschitzScalarProduct NormClassOneUP CurrentClassOneCompactPlateau
  NormDiffeomorphismActualDifferentialInverse CurrentMapDifferential
  InnerNorm HilbertFormCompactness LipschitzUP CurrentSpaces
  CurrentProperSupport CurrentSplitMapProperSupport CurrentTangentChartScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDiffeomorphicChart.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation Im i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Local i j :=
  (@is_locally_metric_lipschitz R (XT i) (XT j) (Full i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j m (Full i) (hFull i)
    (Full j) T f (Im i)).
Variables (g h : X n -> X n).
Hypothesis hG : is_norm_diffeomorphism (hNX n) (hNX n)
  (Full n) (Full n) g h 1%N.
Variables (i : Hom (X m) (X n)) (k : Hom (X n) (X m)).
Hypothesis hi : cancel i k.
Variable b : X n.
Local Notation f := (fun x : X m => b + i x).
Local Notation F := (fun x : X m => g (f x)).
Local Notation D x := (hom_comp
  (@current_map_differential R n n (Full n) g (f x)) i).

(** Source for [current_tangent_diffeomorphic_chart_class]:
    The affine chart composed with the class-one diffeomorphism in
    4.3.17(1), p. 457, is class one. *)
Lemma current_tangent_diffeomorphic_chart_class :
  norm_class (hNX m) (hNX n) (Full m) F 1%N.
Proof.
have [hAff _ _ _] := @affine_isomorphism R (X m) (X n) (hom_as_linear i) b.
have hF := @euclidean_affine_map_smooth R m n (Full m) (hFull m) f hAff 1%N.
exact: (@norm_class_compose_on R (X m) (X n) (X n) (NX m) (NX n) (NX n)
  (hNX m) (hNX n) (hNX n) (Full m) (Full n) f g 1%N (Im m) hF
  (norm_diffeomorphism_forward_class hG)).
Qed.

(** Source for [current_tangent_diffeomorphic_chart_derivative]:
    The chart derivative in the diffeomorphic case of 4.3.17(1), p. 457, is
    the differential of the ambient map composed with the affine injection. *)
Lemma current_tangent_diffeomorphic_chart_derivative x :
  has_norm_differential (NX m) (NX n) (Full m) F x (D x).
Proof.
have hI := @norm_finite_linear_bounded R (X m) (X n) (NX m) (NX n)
  (hNX m) (hNX n) m (@coordinate_basis R m) (@coordinate_basisP R m) i.
have hLi := @norm_differential_linear R (X m) (X n) (NX m) (NX n)
  (hNX m) (hNX n) (Full m) x i (hFull m x Logic.I) hI.
have hLb := @norm_differential_constant R (X m) (X n) (NX m) (NX n)
  (hNX m) (hNX n) (Full m) x b (hFull m x Logic.I).
have hF := @norm_differential_add R (X m) (X n) (NX m) (NX n) (hNX n)
  (Full m) (fun _ => b) i x 0 i hLb hLi.
rewrite add0r in hF.
have hg := (@norm_class_firstP R (X n) (X n) (NX n) (NX n)
  (hNX n) (hNX n) (Full n) g).1 (norm_diffeomorphism_forward_class hG).
have hLg := @current_class_one_map_differential_actual R n n (Full n) g hg
  (f x) Logic.I.
have hComp := @norm_differential_chain R (X m) (X n) (X n)
  (NX m) (NX n) (NX n) (hNX m) (hNX n) (hNX n) (Full m) (Full n)
  f g x i _ hF hLg.
exact: (@norm_differential_enlarge R (X m) (X n) (NX m) (NX n)
  _ (Full m) F x (D x) (fun _ _ => Logic.I) hComp).
Qed.

(** Source for [current_tangent_diffeomorphic_chart_proper]:
    The composite chart in the diffeomorphic case of 4.3.17(1), p. 457, is
    proper from its continuous global left inverse. *)
Lemma current_tangent_diffeomorphic_chart_proper (T : C m) : Proper m n T F.
Proof.
pose G (y : X n) := k (h y - b).
pose q (y : X n) := k (y-b).
have hq : is_affine_map q.
  have [hAff _ _ _] := @affine_isomorphism R (X n) (X m)
    (hom_as_linear k) (-k b).
  have e y : q y = -k b+k y by rewrite /q (linB (hom_linear k)) addrC.
  by move=> x y c d hcd; rewrite !e hAff.
have hQ := @euclidean_affine_map_smooth R n m (Full n) (hFull n) q hq 1%N.
have hGC := @norm_class_compose_on R (X n) (X n) (X m)
  (NX n) (NX n) (NX m) (hNX n) (hNX n) (hNX m) (Full n) (Full n) h q
  1%N (Im n) (norm_diffeomorphism_inverse_class hG) hQ.
have hFC : continuous (F : XT m -> XT n).
  move=> x; exact: (@norm_class_zero_continuous_at R (X m) (X n)
    (NX m) (NX n) (hNX m) (hNX n) (Full m) F x
    (norm_class_continuous current_tangent_diffeomorphic_chart_class) Logic.I).
apply: (@current_split_map_proper_on_support R h2 m n m (Full m) (Full n)
  (hFull m) T F G (Im m) (Im n) _ hFC (norm_class_continuous hGC))=> x _.
rewrite /G (@norm_diffeomorphism_left_inverse R (X n) (X n) (NX n) (NX n)
  (hNX n) (hNX n) (Full n) (Full n) g h 1 hG (f x) Logic.I).
by rewrite (addrC b (i x)) addrK (hi x).
Qed.

(** Source for [current_tangent_diffeomorphic_chart_left_inverse]:
    The inverse ambient diffeomorphism and coordinate projection give the
    left inverse of the chart on p. 457. *)
Lemma current_tangent_diffeomorphic_chart_left_inverse :
  let G := fun y : X n => k (h y - b) in
  cancel F G /\ continuous (G : XT n -> XT m).
Proof.
move=> G; split.
- move=> x; rewrite /G (@norm_diffeomorphism_left_inverse R (X n) (X n)
    (NX n) (NX n) (hNX n) (hNX n) (Full n) (Full n) g h 1 hG (f x) Logic.I).
  by rewrite (addrC b (i x)) addrK (hi x).
pose q (y : X n) := k (y-b).
have hq : is_affine_map q.
  have [hAff _ _ _] := @affine_isomorphism R (X n) (X m)
    (hom_as_linear k) (-k b).
  have e y : q y = -k b+k y by rewrite /q (linB (hom_linear k)) addrC.
  by move=> x y c d hcd; rewrite !e hAff.
have hQ := @euclidean_affine_map_smooth R n m (Full n) (hFull n) q hq 1%N.
have hGC := @norm_class_compose_on R (X n) (X n) (X m)
  (NX n) (NX n) (NX m) (hNX n) (hNX n) (hNX m) (Full n) (Full n) h q
  1%N (Im n) (norm_diffeomorphism_inverse_class hG) hQ.
move=> y; exact: (@norm_class_zero_continuous_at R (X n) (X m)
  (NX n) (NX m) (hNX n) (hNX m) (Full n) G y
  (norm_class_continuous hGC) Logic.I).
Qed.

(** Source for [current_tangent_diffeomorphic_chart_bounds]:
    The Lipschitz bounds of 4.2.20(d) give positive chart constants for the
    full compact-controlling rescaling. This supports Federer 4.3.17(1), pp.
    457–458. *)
Lemma current_tangent_diffeomorphic_chart_bounds (c d : R) :
  0 < c -> 0 < d ->
  (forall x y, NX n (g x - g y) <= c * NX n (x-y)) ->
  (forall x y, NX n (h x - h y) <= d * NX n (x-y)) ->
  exists a e : R, [/\ 0 < a, 0 < e & forall x y,
    a * NX m (x-y) <= NX n (F x - F y) <= e * NX m (x-y)].
Proof.
move=> hc hd hLip hInv.
have [C1 [hC1 hB1]] := @norm_finite_linear_bounded R (X m) (X n)
  (NX m) (NX n) (hNX m) (hNX n) m
  (@coordinate_basis R m) (@coordinate_basisP R m) i.
have [C2 [hC2 hB2]] := @norm_finite_linear_bounded R (X n) (X m)
  (NX n) (NX m) (hNX n) (hNX m) n
  (@coordinate_basis R n) (@coordinate_basisP R n) k.
have hC1p : 0 < C1 + 1 by lra.
have hC2p : 0 < C2 + 1 by lra.
pose a := ((C2 + 1)*d)^-1.
pose e := c * (C1 + 1).
have ha : 0 < a by rewrite /a invr_gt0 mulr_gt0.
have he : 0 < e by rewrite /e mulr_gt0.
exists a,e; split=> // x y.
have ef : f x - f y = i (x-y).
  by rewrite (linB (hom_linear i)) !opprD addrACA subrr add0r.
apply/andP; split.
- have hBack := hInv (F x) (F y).
  rewrite !(@norm_diffeomorphism_left_inverse R (X n) (X n) (NX n) (NX n)
    (hNX n) (hNX n) (Full n) (Full n) g h 1 hG _ Logic.I) ef in hBack.
  have hBound := hB2 (i (x-y)).
  rewrite hi in hBound.
  have hFat : C2 <= C2+1 by rewrite lerDl ler01.
  have hStep := ler_wpM2r (real_seminorm_nonnegative (hNX n).1 (i (x-y))) hFat.
  have hGoal := le_trans hBound (le_trans hStep
    (ler_wpM2l (ltW hC2p) hBack)).
  rewrite /a mulrC.
  rewrite (ler_pdivrMr _ _ (mulr_gt0 hC2p hd)) mulrC -mulrA.
  exact hGoal.
have hFat : C1 <= C1+1 by rewrite lerDl ler01.
have hStep := ler_wpM2r (real_seminorm_nonnegative (hNX m).1 (x-y)) hFat.
have hL := hLip (f x) (f y).
rewrite ef in hL.
apply: le_trans hL _.
have hCap := ler_wpM2l (ltW hc) (le_trans (hB1 (x-y)) hStep).
rewrite /e -mulrA.
exact hCap.
Qed.
End CurrentTangentDiffeomorphicChart.
