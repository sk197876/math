(** Federer (1969), 5.2.9, p. 545, with a parameter, as needed for the
    uniform estimate of 5.2.13, p. 551. If -1 < lambda,
      phi(s) = |s|^lambda (alpha + beta log|s|)     for s <> 0,
    U is an open subset of R^q and T is a map of class infinity on the
    set of pairs (p, u) in R^q x R^m with p in U and u <> 0, then
      (p, x) |-> int_{S^(m-1)} phi(x . u) T(p, u) dH^(m-1) u
    is of class infinity on the set of pairs (p, x) with p in U and
    x <> 0. The proof is that of 5.2.9 with the parameter p carried
    through: near (p0, b) one rotates by the local frames R(x) of
    3.2.47 and differentiates
      int phi(w_j) T(p, <w, R(x)>) dH^(m-1) w
    under the integral sign with respect to (p, x). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP RealMetricBackground RealNormUP
  NormMetric NormDifferentialUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness EuclideanCoordinateMetric EuclideanCoordinateTopology
  OrthogonalMaps NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormRegularityBilinear NormRegularityFiniteSum
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps
  EuclideanBlockHomDifference
  CompleteMetricUP VectorDaniellHypotheses HausdorffMeasure MeasureUP
  MeasurableFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasureVectorIntegralUP MeasureVectorIntegralAlmostEquality
  TotalVectorIntegralArithmetic RealPower RealExponentialSealed
  EssentialKernelHigherDilation SphereIntegralOpenClass
  SphereIntegralRadialSmooth SphereIntegralLocalFrame SphereIntegralRotation
  SphereIntegralWeight SphereIntegralProfile SphereIntegralBlock
  SphereIntegralParametric SphereIntegralKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BlockClass.
Variable R : realType.
Variables q m : nat.
Local Notation Q := (R_n R q).
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (q + m)).
Local Notation NQ := (inner_norm (@euclidean_inner_productP R q)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (q + m))).
Local Notation hNQ := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (q + m))).
Local Notation pr := (@block_pair R q m).
Local Notation pr1 := (@block_first R q m).
Local Notation pr2 := (@block_last R q m).

(** Source for [block_first_add]: linearity of the first factor of
    R^(q+m) = R^q x R^m, Federer 2.6.5, p. 120. *)
Lemma block_first_add (z h : Z) : pr1 (z + h) = pr1 z + pr1 h.
Proof.
by rewrite -{1}(block_pair_split z) -{1}(block_pair_split h) -block_pair_add
  block_pair_first.
Qed.

(** Source for [block_last_add]: Federer 2.6.5, p. 120. *)
Lemma block_last_add (z h : Z) : pr2 (z + h) = pr2 z + pr2 h.
Proof.
by rewrite -{1}(block_pair_split z) -{1}(block_pair_split h) -block_pair_add
  block_pair_last.
Qed.

(** Source for [block_first_norm]: |p| <= |(p, x)|, Federer 2.6.5,
    p. 120. *)
Lemma block_first_norm (z : Z) : NQ (pr1 z) <= NZ z.
Proof. by rewrite -{2}(block_pair_split z); exact: block_pair_first_norm. Qed.

(** Source for [block_last_norm]: |x| <= |(p, x)|, Federer 2.6.5,
    p. 120. *)
Lemma block_last_norm (z : Z) : NX (pr2 z) <= NZ z.
Proof. by rewrite -{2}(block_pair_split z); exact: block_pair_last_norm. Qed.

(** Source for [block_pair_decomposition]: (p, x) = (p, 0) + (0, x),
    Federer 2.6.5, p. 120. *)
Lemma block_pair_decomposition (p : Q) (x : X) :
  pr p x = @euclidean_first_injection R q m p +
    @euclidean_last_injection R q m x.
Proof. by rewrite -block_pair_add addr0 add0r. Qed.

(** Source for [block_pair_basis_last]: (p, x + t e_i) =
    (p, x) + t e_(q + i) in R^(q+m), Federer 2.6.5, p. 120. *)
Lemma block_pair_basis_last (p : Q) (x : X) (i : 'I_m) (t : R) :
  pr p (x + t *: @coordinate_basis R m i) =
    pr p x + t *: @coordinate_basis R (q + m) (rshift q i).
Proof.
rewrite euclidean_block_basis_right -/(pr _ _).
by rewrite -block_pair_scale scaler0 -block_pair_add addr0.
Qed.

Variable D : lmodType R.
Variable ND : D -> R.
Hypothesis hND : is_real_norm ND.
Variable A : D -> Prop.

(** Source for [block_first_class]: the first factor of a map of
    class k is of class k, Federer 3.1.11, p. 221, since the
    projection R^(q+m) -> R^q is linear. *)
Lemma block_first_class (f : D -> Z) k :
  norm_class hND hNZ A f k -> norm_class hND hNQ A (fun x => pr1 (f x)) k.
Proof.
move=> hf.
have hB : norm_bounded_linear NZ NQ (@euclidean_first_block_map R q m).
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r; exact: block_first_norm.
have h := norm_class_postcompose_linear hNQ hB hf.
by apply: (norm_class_domain_agreement _ h).
Qed.

(** Source for [block_last_class]: Federer 3.1.11, p. 221. *)
Lemma block_last_class (f : D -> Z) k :
  norm_class hND hNZ A f k -> norm_class hND hNX A (fun x => pr2 (f x)) k.
Proof.
move=> hf.
have hB : norm_bounded_linear NZ NX (@euclidean_last_block_map R q m).
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r; exact: block_last_norm.
have h := norm_class_postcompose_linear hNX hB hf.
by apply: (norm_class_domain_agreement _ h).
Qed.

(** Source for [block_pair_class]: the map x |-> (f(x), g(x)) into
    R^q x R^m is of class k if f and g are, Federer 3.1.11, p. 221. *)
Lemma block_pair_class (f : D -> Q) (g : D -> X) k :
  norm_class hND hNQ A f k -> norm_class hND hNX A g k ->
  norm_class hND hNZ A (fun x => pr (f x) (g x)) k.
Proof.
move=> hf hg.
have hB1 : norm_bounded_linear NQ NZ (@euclidean_first_injection_map R q m).
  exists 1; split; first exact: ler01.
  move=> p; rewrite mul1r.
  change (NZ (pr p 0) <= NQ p); by rewrite block_pair_first_zero_norm.
have hB2 : norm_bounded_linear NX NZ (@euclidean_last_injection_map R q m).
  exists 1; split; first exact: ler01.
  move=> x; rewrite mul1r.
  change (NZ (pr 0 x) <= NX x); by rewrite block_pair_last_zero_norm.
have h := norm_class_add (norm_class_postcompose_linear hNZ hB1 hf)
  (norm_class_postcompose_linear hNZ hB2 hg).
apply: (norm_class_domain_agreement _ h)=> x _.
by rewrite block_pair_decomposition.
Qed.

(** Source for [block_identity_class]: the identity of an open
    subset of R^(q+m) is of class k, Federer 3.1.11, p. 221. *)
Lemma block_identity_class (B : Z -> Prop) k :
  (forall z, B z -> norm_domain_interior NZ B z) ->
  norm_class hNZ hNZ B (fun z => z) k.
Proof.
move=> hB.
have hL : norm_bounded_linear NZ NZ (hom_of_linear (linear_id Z)).
  exists 1; split; first exact: ler01.
  by move=> z; rewrite hom_of_linearE mul1r.
have h := @norm_class_linear R Z Z NZ NZ hNZ hNZ B
  (hom_of_linear (linear_id Z)) k hB hL.
apply: (norm_class_domain_agreement _ h)=> z _.
by rewrite hom_of_linearE.
Qed.
End BlockClass.

Section ProductDomain.
Variable R : realType.
Variables q m : nat.
Local Notation Q := (R_n R q).
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (q + m)).
Local Notation NQ := (inner_norm (@euclidean_inner_productP R q)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (q + m))).
Local Notation pr1 := (@block_first R q m).
Local Notation pr2 := (@block_last R q m).

(** Source for [product_domain]: the set U x W of pairs (p, x) in
    R^q x R^m with p in U and x in W, Federer 2.6.5, p. 120. *)
Definition product_domain (U : Q -> Prop) (W : X -> Prop) (z : Z) : Prop :=
  U (pr1 z) /\ W (pr2 z).

(** Source for [product_domain_interior]: the product of two open
    sets is open, Federer 2.6.5, p. 120. *)
Lemma product_domain_interior (U : Q -> Prop) (W : X -> Prop) (z : Z) :
  (forall p, U p -> norm_domain_interior NQ U p) ->
  (forall x, W x -> norm_domain_interior NX W x) ->
  product_domain U W z -> norm_domain_interior NZ (product_domain U W) z.
Proof.
move=> hU hW [hz1 hz2].
have [r1 [hr1 hB1]] := hU _ hz1.
have [r2 [hr2 hB2]] := hW _ hz2.
exists (Num.min r1 r2); split; first by rewrite lt_min hr1 hr2.
move=> h; rewrite lt_min=> /andP [h1 h2]; split.
- rewrite block_first_add; apply: hB1.
  exact: le_lt_trans (block_first_norm h) h1.
- rewrite block_last_add; apply: hB2.
  exact: le_lt_trans (block_last_norm h) h2.
Qed.
End ProductDomain.

Section ParametricSphereKernel.
Variable R : realType.
Variables q n : nat.
Local Notation m := n.+1.
Local Notation Q := (R_n R q).
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (q + m)).
Local Notation W := (R_n R (q + m + m)).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation NQ := (inner_norm (@euclidean_inner_productP R q)).
Local Notation hNQ := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (q + m))).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (q + m))).
Local Notation NW := (inner_norm (@euclidean_inner_productP R (q + m + m))).
Local Notation hNW :=
  (inner_norm_real_norm (@euclidean_inner_productP R (q + m + m))).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation eps := (@coordinate_basis R m).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation pr := (@block_pair R q m).
Local Notation pr1 := (@block_first R q m).
Local Notation pr2 := (@block_last R q m).
Local Notation qr := (@block_pair R (q + m) m).
Local Notation qr1 := (@block_first R (q + m) m).
Local Notation qr2 := (@block_last R (q + m) m).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.
Variables lambda alpha beta : R.
Hypothesis hlambda : -1 < lambda.
Variable phi : R -> R.
Hypothesis hphi :
  forall s, s != 0 -> phi s = kernel_profile lambda alpha beta s.
Variable U : Q -> Prop.
Hypothesis hU : forall p, U p -> norm_domain_interior NQ U p.
Local Notation D := (@block_domain R q m U).
Variable T : Z -> V.
Hypothesis hT : norm_class_all_orders hNZ hNV D T.

(** Source for [parametric_sphere_kernel]: the value
      K(p, x) = int_{S^(m-1)} phi(x . u) T(p, u) dH^(m-1) u
    of Federer 5.2.9, p. 545, for the map u |-> T(p, u), regarded as
    a function of (p, x) in R^q x R^m = R^(q+m). *)
Definition parametric_sphere_kernel (z : Z) : V :=
  sphere_kernel hNV phi (fun u => T (pr (pr1 z) u)) (pr2 z).

(** Source for [parametric_frame_integrand]: the map
    ((p, x), w) |-> T(p, <w, R(x)>) of Federer 5.2.9, p. 545, with the
    parameter p. *)
Definition parametric_frame_integrand (Rf : X -> Hom X X) (zz : W) : V :=
  T (pr (pr1 (qr1 zz)) (\sum_i (qr2 zz) i *: Rf (pr2 (qr1 zz)) (eps i))).

(** Source for [parametric_frame_integrandE]: Federer 5.2.9,
    p. 545. *)
Lemma parametric_frame_integrandE (Rf : X -> Hom X X) (z : Z) (w : X) :
  parametric_frame_integrand Rf (qr z w) = T (pr (pr1 z) (Rf (pr2 z) w)).
Proof.
by rewrite /parametric_frame_integrand block_pair_first block_pair_last
  frame_sum_eval.
Qed.

(** Source for [parametric_frame_integrand_smooth]: Federer 5.2.9,
    p. 545. If the columns of R are of class infinity on an open set
    W0 of R^m and R(x) is orthogonal for x in W0, then
    ((p, x), w) |-> T(p, <w, R(x)>) is of class infinity on the set of
    triples with p in U, x in W0 and w <> 0. *)
Lemma parametric_frame_integrand_smooth (W0 : X -> Prop)
    (Rf : X -> Hom X X) :
  (forall x, W0 x -> norm_domain_interior N W0 x) ->
  (forall i, norm_class_all_orders hN hN W0 (fun x => Rf x (eps i))) ->
  (forall x, W0 x -> is_orthogonal_map dot dot (hom_as_linear (Rf x))) ->
  norm_class_all_orders hNW hNV
    (@block_domain R (q + m) m (product_domain U W0))
    (parametric_frame_integrand Rf).
Proof.
move=> hW0 hCol hOrth k.
pose O := @block_domain R (q + m) m (product_domain U W0).
have hPD z : product_domain U W0 z ->
    norm_domain_interior NZ (product_domain U W0) z.
  exact: product_domain_interior.
have hO : forall z, O z -> norm_domain_interior NW O z.
  exact: (@block_domain_interior R (q + m) m _ hPD).
have hId := block_identity_class k hO.
have hZ := block_first_class hId.
have hP := block_first_class hZ.
have hX := block_last_class hZ.
have hColW i : norm_class hNW hN O
    (fun zz => Rf (pr2 (qr1 zz)) (eps i)) k.
  apply: (@norm_class_compose_on R W X X NW N N hNW hN hN O W0 _ _ k _ hX
    (hCol i k)).
  by move=> zz [[_ hzz] _].
have hLast := block_last_class hId.
have hCoord i : norm_class hNW hNR O (fun zz : W => ((qr2 zz) i : R^o)) k.
  pose L := hom_of_linear (@sphere_coordinate_functional R m i).
  have hLB : norm_bounded_linear N NR L.
    exists 1; split; first exact: ler01.
    move=> x; rewrite mul1r hom_of_linearE.
    exact: euclidean_coordinate_norm_bound.
  apply: (norm_class_domain_agreement _ (norm_class_postcompose_linear hNR
    hLB hLast))=> zz _.
  by rewrite hom_of_linearE.
have hSum : norm_class hNW hN O
    (fun zz => \sum_i (qr2 zz) i *: Rf (pr2 (qr1 zz)) (eps i)) k.
  apply: (@norm_class_finite_sum R W X NW N hNW hN O 'I_m
    (fun i zz => (qr2 zz) i *: Rf (pr2 (qr1 zz)) (eps i)) k hO)=> i.
  exact: (norm_class_scalar_product (hCoord i) (hColW i)).
have hPair := block_pair_class hP hSum.
apply: (@norm_class_compose_on R W Z V NW NZ NV hNW hNZ hNV O D _ T k
  _ hPair (hT k)).
move=> zz [[hzp hzx] hw].
apply: block_pair_domain=> //.
rewrite frame_sum_eval.
rewrite -(inner_norm_gt0 ip) (orthogonal_norm_preserved _ (hOrth _ hzx)).
by rewrite inner_norm_gt0.
Qed.

(** Source for [parametric_sphere_kernel_local]: Federer 5.2.9,
    p. 545, with the parameter p. Every (p0, b) with p0 in U and
    b <> 0 has an open neighbourhood B of pairs with p in U and x <> 0,
    and a map G of class infinity on B with
      G(p, x) = int_{S^(m-1)} phi(x . u) T(p, u) dH^(m-1) u
    for (p, x) in B, namely
      G(p, x) = |x|^lambda [ int phi(w_j) T(p, <w, R(x)>) dH^(m-1) w
               + log|x| int psi(w_j) T(p, <w, R(x)>) dH^(m-1) w ]. *)
Lemma parametric_sphere_kernel_local (z0 : Z) : D z0 ->
  exists B : Z -> Prop, B z0 /\ (forall z, B z -> D z) /\
    (forall z, B z -> norm_domain_interior NZ B z) /\
    exists G : Z -> V, norm_class_all_orders hNZ hNV B G /\
      forall z, B z -> is_measure_vector_integral H
        (partial_function_total (fun u =>
          (sphere_kernel_integrand phi (fun u => T (pr (pr1 z) u)) (pr2 z) u
            : Vm))) (G z).
Proof.
move=> [hz0p hz0x].
have [j [W0 [Rf [hW0b [hW00 [hW0i [_ [hCol [hOrth [_ hDot]]]]]]]]]] :=
  sphere_local_frame hz0x.
pose B := product_domain U W0.
have hBi z : B z -> norm_domain_interior NZ B z.
  exact: product_domain_interior.
have hPsi := parametric_frame_integrand_smooth hW0i hCol hOrth.
have [hAM [hAS [hBM hBS]]] := kernel_weight_hypotheses alpha beta hlambda j.
pose hA := sphere_coordinate_weight j (kernel_profile lambda alpha beta).
pose hB := sphere_coordinate_weight j (fun s => beta * real_power `|s| lambda).
have hAOff : forall w, ~ S w -> hA w = 0.
  by move=> w hw; rewrite /hA /sphere_coordinate_weight; case: pselect.
have hBOff : forall w, ~ S w -> hB w = 0.
  by move=> w hw; rewrite /hB /sphere_coordinate_weight; case: pselect.
have [hFA hIA] := @parametric_integral_smooth R (q + m) m (m - 1) V NV hNV
  hVs hVc hA hAM hAS hAOff B hBi _ hPsi.
have [hFB hIB] := @parametric_integral_smooth R (q + m) m (m - 1) V NV hNV
  hVs hVc hB hBM hBS hBOff B hBi _ hPsi.
pose FA := @parametric_integral R (q + m) m (m - 1) V NV hNV hA
  (parametric_frame_integrand Rf).
pose FB := @parametric_integral R (q + m) m (m - 1) V NV hNV hB
  (parametric_frame_integrand Rf).
pose G z := real_power (N (pr2 z)) lambda *:
  (FA z + log (N (pr2 z)) *: FB z).
exists B; split; first by split.
split; first by move=> z [hzp hzx]; split=> //; exact: hW00.
split; first exact: hBi.
exists G; split.
  move=> k.
  have hLast := block_last_class (block_identity_class k hBi).
  have hBP : forall z, B z -> punctured (pr2 z).
    by move=> z [_ hzx]; exact: hW00.
  have hP := @norm_class_compose_on R Z X R^o NZ N NR hNZ hN hNR B punctured
    _ _ k hBP hLast (radial_power_norm_class ip lambda k).
  have hL := @norm_class_compose_on R Z X R^o NZ N NR hNZ hN hNR B punctured
    _ _ k hBP hLast (radial_logarithm_norm_class ip k).
  exact: (norm_class_scalar_product hP (norm_class_add (hFA k)
    (norm_class_scalar_product hL (hFB k)))).
move=> z hz.
have [hzp hzx] := hz.
pose x := pr2 z.
have hx0 : x != 0 := hW00 _ hzx.
have hNx : 0 < N x by rewrite inner_norm_gt0.
apply: (sphere_vector_integral_rotation_inverse (hOrth x hzx)).
have hSB := @total_vector_integral_scale R _ V NV hNV H hH _ _ (log (N x))
  (hIB z hz).
have hAdd := @total_vector_integral_add R _ V NV hNV H hH _ _ _ _ (hIA z hz)
  hSB.
have hS := @total_vector_integral_scale R _ V NV hNV H hH _ _
  (real_power (N x) lambda) hAdd.
apply: (@measure_vector_integral_almost_equal R _ V NV hNV H hH _ _ _ hS).
apply/measure_almost_equal_total.
apply: (@measure_null_subset R _ H hH _ _ _ (sphere_coordinate_zero_null R j)).
move=> w /= hne.
have hw : S w.
  apply: contrapT=> hw; apply: hne.
  rewrite (hAOff w hw) (hBOff w hw) !scale0r scaler0 addr0 scaler0.
  by case: pselect.
split=> //; apply: contrapT=> hwj; apply: hne.
have hwj' : w j != 0 by apply/eqP.
rewrite /hA /hB /sphere_coordinate_weight.
case: pselect=> [hSw|hSw]; last by [].
rewrite (negbTE hwj') !parametric_frame_integrandE (hDot x w hzx) hphi;
  last by rewrite mulf_neq0 // gt_eqF.
rewrite (kernel_profile_dilation _ _ _ hNx hwj').
by rewrite scalerA -scalerDl scalerA.
Qed.

(** Source for [parametric_sphere_kernel_smooth]: Federer 5.2.9,
    p. 545, with the parameter p: K is of class infinity on the set of
    pairs (p, x) with p in U and x <> 0, and
      K(p, x) = int_{S^(m-1)} phi(x . u) T(p, u) dH^(m-1) u
    there. *)
Theorem parametric_sphere_kernel_smooth :
  norm_class_all_orders hNZ hNV D parametric_sphere_kernel /\
  forall z, D z -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      (sphere_kernel_integrand phi (fun u => T (pr (pr1 z) u)) (pr2 z) u
        : Vm))) (parametric_sphere_kernel z).
Proof.
have hDi := @block_domain_interior R q m U hU.
split.
  move=> k.
  apply: (@open_class_local R (q + m) V NV hNV k D parametric_sphere_kernel
    hDi)=> z hz.
  have [B [hBz [hBD [hBi [G [hG hI]]]]]] := parametric_sphere_kernel_local hz.
  exists B; split=> //; split=> //.
  apply: (norm_class_domain_agreement _ (hG k))=> z' hz'.
  by rewrite /parametric_sphere_kernel (sphere_kernelE (hI z' hz')).
move=> z hz.
have [B [hBz [_ [_ [G [_ hI]]]]]] := parametric_sphere_kernel_local hz.
rewrite /parametric_sphere_kernel (sphere_kernelE (hI z hBz)).
exact: hI.
Qed.
End ParametricSphereKernel.
