(** Allard (1972), 3.5(1)(c), printed p. 432, for M = U = R^n and k ≤ n:
    V ∈ IV_k(R^n) if and only if V ∈ RV_k(R^n) and Θ^k(‖V‖, a) is a
    nonnegative integer for ‖V‖ almost all a ([allard_3_5_1_c]). The
    “only if” half ([allard_3_5_1_c_only_if]) evaluates the density
    Σ_i c_i 1_{E_i} of a representation with integer coefficients. The
    “if” half ([allard_3_5_1_c_if]) writes the density θ of a rectifiable
    representation as Σ_l 1_{E_l} with E_l = {θ ≥ l + 1} outside an H^k
    null set, and identifies V with Σ_l v(E_l) through the integral formula
    of 3.3 ([allard_density_sum_varifold]). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal topology
  normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric PartialFunctionUP
  PartialZeroExtension MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic BorelRegularMeasureUP TopologicalBorel MetricClosedBalls
  MeasurableFunctionUP MeasurePushforward RadonMeasureUP
  CompactSupportFunctionUP EuclideanClosedBallCompact MeasureDensityUP
  MeasureDensity MeasureDensityTransfer DensityCellBounds
  MeasureUpperIntegralMonotone NonnegativeSum MeasureFiniteClosure
  MetricDensities CountableOrderIntervals ExtendedRealOrderTopology
  CountablyMeasureRectifiableOperations HausdorffMeasure HilbertFormCompactness
  NormMetric PartialFunctionBasic NonnegativeSumSupport
  NonnegativeSumRestriction NonnegativeSumNatPrefix PartialFunctionPreimages.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardTangentMeasurability AllardRectifiableSum AllardRectifiableIntegral
  AllardRectifiableTangent AllardRectifiableVarifolds
  AllardRectifiableStructure AllardRectifiabilityCriterion AllardDisintegration
  AllardRectifiableDensity AllardRectifiableSeries
  AllardRectifiableDisintegration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NaturalSums.
Variable R : realType.

(** Source for [allard_natural_sum]: Federer 2.1.1, p. 52: a finite sum
    Σ_i f(i) of nonnegative integers f(i) is a nonnegative integer. The
    finite partial sums are integers bounded by the sum; the largest of
    them is the sum. Supporting lemma. *)
Lemma allard_natural_sum (f : nat -> nat) :
  (nonnegative_sum [set: nat] (fun i => ((f i)%:R : R)%:E) < +oo)%E ->
  exists m : nat,
    nonnegative_sum [set: nat] (fun i => ((f i)%:R : R)%:E) = ((m%:R : R)%:E).
Proof.
set s := nonnegative_sum _ _ => hs.
have hs0 : (0 <= s)%E := nonnegative_sum_nonnegative _ _.
have hsf : s \is a fin_num by rewrite ge0_fin_numE.
have hfs (B : {fset nat}) :
    (\sum_(x <- B) ((f x)%:R : R)%:E = (((\sum_(x <- B) f x)%N%:R : R)%:E))%E.
  by rewrite sumEFin natr_sum.
have hle (B : {fset nat}) : (((\sum_(x <- B) f x)%N%:R : R)%:E <= s)%E.
  by rewrite -hfs; exact: nonnegative_sum_upper.
pose N := Num.bound (fine s).
have hN : fine s < N%:R by apply: archi_boundP; exact: fine_ge0.
pose P := fun m : nat =>
  `[< exists B : {fset nat}, (\sum_(x <- B) f x)%N = m >].
have hP0 : exists m, P m.
  by exists 0%N; apply/asboolP; exists fset0; rewrite big_nil.
have hPN m : P m -> (m <= N)%N.
  move=> /asboolP [B hB]; have := hle B; rewrite hB -(fineK hsf) lee_fin=> h.
  by rewrite -(ler_nat R); apply: ltW; exact: le_lt_trans h hN.
have [m hm hmax] := ex_maxnP hP0 hPN.
exists m; apply/eqP; rewrite eq_le; apply/andP; split.
- apply: nonnegative_sum_least=> B _; rewrite hfs lee_fin ler_nat.
  by apply: hmax; apply/asboolP; exists B.
- by move/asboolP: hm=> [B <-]; exact: hle.
Qed.

(** Source for [allard_natural_prefix_sum]: Federer 2.1.1, p. 52:
    Σ_l 1_{l < m} = m. Supporting lemma. *)
Lemma allard_natural_prefix_sum (m : nat) :
  nonnegative_sum [set: nat] (fun l => if l \in [set l | (l < m)%N]
    then (1%R : R)%:E else 0%E) = ((m%:R : R)%:E).
Proof.
rewrite nonnegative_sum_restrict setTI.
elim: m=> [|m ih]; first by rewrite nonnegative_sum_nat_prefix_zero.
rewrite nonnegative_sum_nat_prefix_succ; last by move=> _; exact: lee01.
by rewrite ih -EFinD natr1.
Qed.

End NaturalSums.

Section IntegralDensity.
Variable R : realType.
Variables n k : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation NX := (inner_norm_real_norm hBn).
Local Notation RNM := (real_norm_metric_space NX).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Local Notation HK := (@hausdorff_measure R RnM k).
Local Notation tau mu := (@approximate_tangent_plane R n k mu).
Local Notation locrect E := (@is_locally_rectifiable_set R n k E).
Local Notation thf c E := (@rectifiable_sum_density_function R n c E).
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).

(** Source for [allard_3_5_1_c_only_if]: Allard 3.5(1)(c), “only if”,
    p. 432: if V ∈ IV_k(R^n), then Θ^k(‖V‖, a) is a nonnegative integer for
    ‖V‖ almost all a. For V = Σ_i c_i v(E_i) with positive integers c_i,
    Θ^k(‖V‖, a) = Σ_i c_i 1_{E_i}(a) at ‖V‖ almost all a
    ([rectifiable_sum_density_ae]), and this sum is finite there
    ([rectifiable_sum_density_positive_finite]); a finite sum of
    nonnegative integers is an integer ([allard_natural_sum]). Direct
    formalisation. *)
Theorem allard_3_5_1_c_only_if (V : set GB -> \bar R) :
  is_integral_varifold V ->
  measure_almost_everywhere (varifold_weight V) [set a | exists m : nat,
    partial_function_graph (@metric_density R RNM k (varifold_weight V)) a
      ((m%:R : R)%:E)].
Proof.
move=> [hV [c [E [Ws [hc hE hW hsum]]]]].
pose cR i : R := (c i)%:R.
have hcR i : 0 < cR i by rewrite ltr0n.
have hw : varifold_weight V = @rectifiable_sum_measure R n k cR E :=
  rectifiable_varifold_weight hE hW hsum.
have [hWm hWr] := allard_3_1 hV.
have hfin (K : set RnM) (hK : compact K) :
    (@rectifiable_sum_measure R n k cR E K < +oo)%E.
  by rewrite -hw; apply: (radon_compact_finite hWr).
have hA := @rectifiable_sum_density_ae R n k cR E hcR hE hfin.
have hP := @rectifiable_sum_density_positive_finite R n k cR E hcR hE hfin.
have [hHm _] := @hausdorff_measure_laws R n k.
rewrite hw.
set mu := @rectifiable_sum_measure R n k cR E.
have hmum : is_measure mu by rewrite /mu -hw.
set G := [set x | partial_function_graph (@metric_density R RNM k mu) x
  (@rectifiable_sum_density R n cR E x)].
have hG : measure_almost_everywhere mu G.
  rewrite /measure_almost_everywhere /mu /rectifiable_sum_measure.
  apply: nonnegative_sum_zero=> i _.
  suff -> : HK (E i `&` ~` G) = 0%E by rewrite mule0.
  by apply: (measure_null_subset hHm _ hA)=> x [_ hx]; split.
apply: (measure_almost_everywhere_mono hmum _
  (measure_almost_everywhere_and hmum hG hP))=> x [hg [t [ht htg]]].
have heq := partial_function_single_valued hg htg.
have hform : @rectifiable_sum_density R n cR E x = nonnegative_sum [set: nat]
    (fun i => (((if `[< E i x >] then c i else 0%N)%:R : R)%:E)).
  rewrite /rectifiable_sum_density; apply: nonnegative_sum_ext=> i _.
  by case: (asboolP (E i x)).
have hfin' : (nonnegative_sum [set: nat]
    (fun i => (((if `[< E i x >] then c i else 0%N)%:R : R)%:E)) < +oo)%E.
  by rewrite -hform heq ltry.
have [m hm] := allard_natural_sum hfin'.
by exists m; rewrite -hm -hform.
Qed.

(** Source for [allard_density_cell_bound]: Federer 2.4.10, p. 85, and
    2.4.8, p. 84: if ν = H^k⌞θ, S is H^k measurable, a > 0 and θ ≥ a on S,
    then a H^k(S) ≤ ν(S). Supporting lemma. *)
Lemma allard_density_cell_bound (nu : set RnM -> \bar R)
    (th : RnM -> extended_real_line R) (S : set RnM) (a : R) :
  is_measure_density HK (partial_function_total th) nu ->
  measure_measurable HK S -> 0 < a ->
  (forall x, S x -> (a%:E <= th x)%E) -> (a%:E * HK S <= nu S)%E.
Proof.
move=> hdth hS ha hSa.
have [hHm _] := @hausdorff_measure_laws R n k.
pose cst := partial_function_total
  (fun _ : RnM => (a%:E : extended_real_line R)).
have hn := measure_with_density_laws HK cst.
have [h1 _] := density_measurable_cell_bounds hHm hn hS (ltW ha) (ltW ha)
  (fun x _ => ex_intro _ a%:E (conj erefl (conj (lexx _) (lexx _)))).
apply: le_trans h1 _.
rewrite (hn S) (hdth S).
apply: (measure_upper_integral_monotone hHm).
apply: (measure_almost_everywhere_mono hHm _
  (measure_almost_everywhere_true hHm))=> x _.
case: (pselect (S x))=> hx.
- exists a%:E, (th x); split.
    by apply/partial_function_zero_extension_graph; left.
  split; last exact: hSa x hx.
  by apply/partial_function_zero_extension_graph; left.
- exists 0%E, 0%E; split.
    by apply/partial_function_zero_extension_graph; right.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_graph; right.
Qed.

(** Source for [allard_density_sum_varifold]: Allard 3.3 and blueprint
    al:3.5:lem, pp. 431–432: if ‖V‖ = H^k⌞Σ_i c_i 1_{E_i} with c_i > 0
    and locally (H^k, k) rectifiable E_i, and V^{(a)} is the Dirac measure
    at Tan^k(‖V‖, a) for ‖V‖ almost all a, then V = Σ_i c_i v(E_i). Both
    sides are the image of ‖V‖ under [x ↦ (x, t(x))] for a Borel version t
    of Tan^k(‖V‖, ·) ([allard_rectifiable_sum_weight],
    [allard_disintegration_pushforward], [rectifiable_varifold_pushforward]).
    Supporting lemma. *)
Lemma allard_density_sum_varifold (V : set GB -> \bar R) (c : nat -> R)
    (E : nat -> set RnM) :
  (k <= n)%N -> is_varifold V -> (forall i, 0 < c i) ->
  (forall i, locrect (E i)) ->
  is_measure_density HK (thf c E) (varifold_weight V) ->
  measure_almost_everywhere (varifold_weight V) [set a | exists S : GA,
    partial_function_graph (tau (varifold_weight V)) a S /\
    forall beta, KA beta -> varifold_disintegration V a beta = beta S] ->
  forall A, V A =
    nonnegative_sum [set: nat] (fun i => ((c i)%:E * set_varifold (E i) A)%E).
Proof.
move=> hkn hV hc hE hd hdis.
have [hWm hWr] := allard_3_1 hV.
pose W := varifold_weight V.
have hmuW : @rectifiable_sum_measure R n k c E = W :=
  allard_rectifiable_sum_weight hc hE hd.
have hm : is_measure (@rectifiable_sum_measure R n k c E) by rewrite hmuW.
have hrr : is_radon_measure (@rectifiable_sum_measure R n k c E).
  by rewrite hmuW.
have [S0 _] := @projection_grassmann_point R n k hkn.
have [t [ht [haet hi]]] := rectifiable_sum_tangent_borel_version hc hm hrr
  (rectifiable_sum_tangent_agree hc hE hm hrr)
  (rectifiable_sum_tangent_measurable hc hE hm hrr) S0.
rewrite hmuW in haet.
pose Vs (A : set GB) :=
  nonnegative_sum [set: nat] (fun i => ((c i)%:E * set_varifold (E i) A)%E).
have hVs : Vs = measure_pushforward (fun x : RnM => ((x, t x) : GB)) W.
  by rewrite -hmuW; exact: (rectifiable_varifold_pushforward
    (V := Vs) (fun A => erefl) hi).
have hVp : V = measure_pushforward (fun x : RnM => ((x, t x) : GB)) W.
  apply: (allard_disintegration_pushforward hV ht).
  apply: (measure_almost_everywhere_mono hWm _
    (measure_almost_everywhere_and hWm hdis haet)).
  move=> a [[S [hS hb]] [S' [hS1 hS2]]] beta hbeta.
  have hSS : S = S' := partial_function_single_valued hS hS1.
  have ht' : t a = S' := hS2.
  by rewrite ht' -hSS; exact: hb beta hbeta.
by move=> A; rewrite hVp -hVs.
Qed.

(** Source for [allard_3_5_1_c_if]: Allard 3.5(1)(c), “if”, p. 432, for
    k ≤ n: if V ∈ RV_k(R^n) and Θ^k(‖V‖, a) is a nonnegative integer for
    ‖V‖ almost all a, then V ∈ IV_k(R^n). Let V = Σ_i c_i v(F_i) and
    θ = Σ_i c_i 1_{F_i}. Since ‖V‖ = Σ_i c_i H^k⌞F_i, the integer condition
    holds at H^k almost all points of each F_i, and Θ^k(‖V‖, ·) = θ at H^k
    almost all points ([rectifiable_sum_density_ae]). Outside the
    resulting H^k null set Z, θ takes integer values, and
    θ = Σ_l 1_{E_l} with E_l = {θ ≥ l + 1} ∖ Z. Each E_l is H^k
    measurable, lies in the union of the F_i, and satisfies
    H^k(E_l ∩ K) ≤ ‖V‖(K) for compact K; hence E_l is locally (H^k, k)
    rectifiable. By 3.5(1)(a), V^{(a)} is the Dirac measure at
    Tan^k(‖V‖, a) for ‖V‖ almost all a, and [allard_density_sum_varifold]
    gives V = Σ_l v(E_l). Direct formalisation. *)
Theorem allard_3_5_1_c_if (V : set GB -> \bar R) : (k <= n)%N ->
  is_rectifiable_varifold V ->
  measure_almost_everywhere (varifold_weight V) [set a | exists m : nat,
    partial_function_graph (@metric_density R RNM k (varifold_weight V)) a
      ((m%:R : R)%:E)] ->
  is_integral_varifold V.
Proof.
move=> hkn hR hint.
have hdis := allard_3_5_1_a_disintegration hkn hR.
have [hV [c [F [Ws [hc hF hWs hsum]]]]] := hR.
have [hWm hWr] := allard_3_1 hV.
have [hHm hHr] := @hausdorff_measure_laws R n k.
pose W := varifold_weight V.
have hw : W = @rectifiable_sum_measure R n k c F :=
  rectifiable_varifold_weight hF hWs hsum.
have hfin (K : set RnM) (hK : compact K) :
    (@rectifiable_sum_measure R n k c F K < +oo)%E.
  by rewrite -hw; apply: (radon_compact_finite hWr).
have hA := @rectifiable_sum_density_ae R n k c F hc hF hfin.
pose th := @rectifiable_sum_density R n c F.
pose B := [set a | ~ exists m : nat,
  partial_function_graph (@metric_density R RNM k W) a ((m%:R : R)%:E)].
have hB : W B = 0%E := hint.
have hFB i : HK (F i `&` B) = 0%E.
  have h : ((c i)%:E * HK (F i `&` B) <= W B)%E.
    rewrite hw /rectifiable_sum_measure.
    exact: (@nonnegative_sum_term _ _ [set: nat]
      (fun i => ((c i)%:E * HK (F i `&` B))%E) i I).
  move: h; rewrite hB pmule_rle0; last by rewrite lte_fin; exact: hc i.
  move=> h; apply/eqP; rewrite eq_le h; exact: (measure_nonnegative hHm).
pose G := [set x | partial_function_graph
  (@metric_density R RNM k (@rectifiable_sum_measure R n k c F)) x (th x)].
pose Z := \bigcup_(i in [set: nat]) (F i `&` B) `|` ~` G.
have hZ : HK Z = 0%E.
  have hU : measure_almost_everywhere HK
      (\bigcap_(i in [set: nat]) ~` (F i `&` B)).
    apply: (measure_almost_everywhere_countable hHm (countableP _))=> i _.
    by rewrite /measure_almost_everywhere setCK; exact: hFB i.
  have hGa : measure_almost_everywhere HK G.
    by apply: (measure_null_subset hHm _ hA)=> x hx; split.
  have := measure_almost_everywhere_and hHm hU hGa.
  rewrite /measure_almost_everywhere; apply: (measure_null_subset hHm).
  move=> x hx [hx1 hx2]; case: hx=> [[i _ hi]|hg] //.
  by exact: hx1 i I hi.
have hZm : measure_measurable HK (~` Z).
  exact: measure_measurable_complement (measure_null_measurable hHm hZ).
have hthm := rectifiable_density_measurable hc hF.
have hoff x : ~ Z x -> exists m : nat, th x = ((m%:R : R)%:E).
  move=> hx.
  have hGx : G x by apply: contrapT=> h; apply: hx; right.
  case: (pselect (exists i, F i x))=> [[i hi]|hn].
  - have hBx : ~ B x by move=> hb; apply: hx; left; exists i.
    have [m hm] := contrapT hBx.
    rewrite hw in hm.
    by exists m; exact: partial_function_single_valued hGx hm.
  - exists 0%N; rewrite /th /rectifiable_sum_density.
    apply: nonnegative_sum_zero=> i _; rewrite asboolF //.
    by move=> h; apply: hn; exists i.
pose E (l : nat) := ~` Z `&` [set x | (((l.+1)%:R : R)%:E <= th x)%E].
have hEm l : measure_measurable HK (E l).
  apply: (measure_measurable_intersection hHm hZm).
  have hO : measure_measurable HK (partial_function_preimage (thf c F)
      [set y : extended_real_line R | (y < ((l.+1)%:R : R)%:E)%E]).
    apply: (measurable_function_open_preimage hthm).
    exact: order_strict_lower_ray_open.
  rewrite /rectifiable_sum_density_function partial_function_total_preimage
    in hO.
  have -> : [set x | (((l.+1)%:R : R)%:E <= th x)%E] =
      ~` ((fun x => (th x : extended_real_line R)) @^-1`
        [set y | (y < ((l.+1)%:R : R)%:E)%E]).
    apply/seteqP; split=> x /=.
    - by move=> h h'; move: h; rewrite leNgt h'.
    - by move=> h; rewrite leNgt; apply/negP.
  exact: measure_measurable_complement hO.
pose th1 := @rectifiable_sum_density R n (fun _ => 1%R) E.
have hEth l x : E l x -> (((l.+1)%:R : R)%:E <= th x)%E.
  by move=> [].
have hEF l x : E l x -> exists i, F i x.
  move=> hx; apply: contrapT=> hn.
  have h0 : th x = 0%E.
    rewrite /th /rectifiable_sum_density.
    apply: nonnegative_sum_zero=> i _; rewrite asboolF //.
    by move=> h; apply: hn; exists i.
  by move: (hEth l x hx); rewrite h0 lee_fin leNgt ltr0Sn.
have hsum1 x : ~ Z x -> th1 x = th x.
  move=> hx; have [m hm] := hoff x hx; rewrite hm.
  rewrite -allard_natural_prefix_sum /th1 /rectifiable_sum_density.
  apply: nonnegative_sum_ext=> l _.
  have hEl : E l x <-> (l < m)%N.
    split.
    - by move=> hl; move: (hEth l x hl); rewrite hm lee_fin ler_nat.
    - by move=> hl; split=> //; rewrite /= hm lee_fin ler_nat.
  case: (pselect (E l x))=> h.
  - by rewrite (asboolT h) (@mem_set _ [set l | (l < m)%N] l (hEl.1 h)).
  - rewrite (asboolF h) (@memNset _ [set l | (l < m)%N] l) //.
    by move=> h'; apply: h; exact: hEl.2 h'.
have hdF : is_measure_density HK (thf c F) W.
  rewrite hw (rectifiable_sum_measure_with_density hc hF);
    [exact: measure_with_density_laws|by rewrite -hw|by rewrite -hw].
have hd1 : is_measure_density HK (thf (fun _ => 1%R) E) W.
  apply: (measure_density_almost_equal hHm hdF).
  have hZa : measure_almost_everywhere HK (~` Z).
    by rewrite /measure_almost_everywhere setCK.
  apply: (measure_almost_everywhere_mono hHm _ hZa)=> x hx.
  exists (th x); split; first by [].
  exact: hsum1 x hx.
have hth1 l x : E l x -> (1%:E <= th1 x)%E.
  move=> hx.
  have h := @nonnegative_sum_term _ _ [set: nat]
    (fun i => if `[< E i x >] then (1%R : R)%:E else 0%E) l I.
  rewrite /= (asboolT hx) in h; exact: h.
have hE l : locrect (E l).
  split; first exact: hEm l.
  move=> K hK; split.
    apply: (countably_measure_rectifiable_subset (E := \bigcup_(i in [set: nat])
      (F i `&` K))).
      move=> x [hx hxK]; have [i hi] := hEF l x hx.
      by exists i=> //; split.
    apply: (countably_measure_rectifiable_countable_union hHm (countableP _)).
    by move=> i _; exact: ((hF i).2 K hK).1.
  have [j hj] := allard_compact_origin_ball hK.
  have hBm : measure_measurable HK (E l `&` cball j).
    apply: (measure_measurable_intersection hHm (hEm l)).
    apply: (borel_regular_borel_measurable hHm hHr).
    exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j%:R).
  have hc1 := allard_density_cell_bound hd1 hBm ltr01
    (fun x hx => hth1 l x hx.1).
  have hWj : (W (E l `&` cball j) < +oo)%E.
    apply: le_lt_trans (measure_mono hWm (@subIsetr _ _ _)) _.
    exact: (radon_compact_finite hWr
      (@euclidean_closed_metric_ball_compact R n (0 : RnM) j%:R)).
  rewrite mul1e in hc1.
  apply: le_lt_trans (_ : HK (E l `&` K) <= HK (E l `&` cball j))%E _.
    by apply: (measure_mono hHm)=> x [h1 h2]; split=> //; exact: hj.
  exact: le_lt_trans hc1 hWj.
have hdis' : measure_almost_everywhere W [set a | exists S : GA,
    partial_function_graph (tau W) a S /\
    forall beta, KA beta -> varifold_disintegration V a beta = beta S].
  apply: (measure_almost_everywhere_mono hWm _ hdis)=> a [S [hS hb]].
  by exists S; split=> // beta hbeta; exact: (hb beta hbeta).2.
have hVE := allard_density_sum_varifold hkn hV (fun _ => ltr01) hE hd1 hdis'.
split=> //.
exists (fun _ => 1%N), E, (fun l => set_varifold (E l)); split=> //.
by move=> l; exact: set_varifold_set_varifold (hE l).
Qed.

(** Source for [allard_3_5_1_c]: Allard 3.5(1)(c), p. 432, for k ≤ n:
    V ∈ IV_k(R^n) if and only if V ∈ RV_k(R^n) and Θ^k(‖V‖, a) is a
    nonnegative integer for ‖V‖ almost all a. The halves are
    [allard_3_5_1_c_only_if] and [allard_3_5_1_c_if]. Direct
    formalisation. *)
Theorem allard_3_5_1_c (V : set GB -> \bar R) : (k <= n)%N ->
  is_integral_varifold V <->
  is_rectifiable_varifold V /\
  measure_almost_everywhere (varifold_weight V) [set a | exists m : nat,
    partial_function_graph (@metric_density R RNM k (varifold_weight V)) a
      ((m%:R : R)%:E)].
Proof.
move=> hkn; split.
- move=> hI; split; first exact: integral_varifold_rectifiable hI.
  exact: allard_3_5_1_c_only_if hI.
- by move=> [hR hint]; exact: allard_3_5_1_c_if hkn hR hint.
Qed.

End IntegralDensity.
