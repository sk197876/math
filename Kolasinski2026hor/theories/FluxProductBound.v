(** MK2, Lemma 6.27(g), p. 27. The product bound for each term
    of the differentiated flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerNormInequalities InnerMetric InnerProductUP
  InnerProductLaws HilbertFormCompactness RealNormUP Bilinear
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm EllipticSystemForms RegularityOmega
  HolderConstant ExtendedSupremumUP RealPower
  HoStatement HoScaledNormLaws HoScaledNormProduct HoStepEstimate
  ExteriorIndices Shuffles NormRegularity NormDifferentialUP ScalarInnerProduct
  RegularityStatement RegularityJetPartials RegularityLinearCalculus CurrentMapDifferential.
From MK2 Require Import CoordinateLeibniz FluxRecursion FluxMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxProducts.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Xmet := (inner_metric_space hX).
Local Notation Hmet := (inner_metric_space hH).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm A :=
  (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2 A).

Definition mk2_6_27_flux_contraction (A : B) (v : H) : H :=
  regularity_riesz (fun s => elliptic_form_value A v s).

Lemma mk2_6_27_flux_contractionE A v s :
  Q (mk2_6_27_flux_contraction A v) s = elliptic_form_value A v s.
Proof.
apply: regularity_rieszE=> a z w.
exact: (elliptic_form_symmetric_bilinear A).1.2 v a z w.
Qed.

Local Notation C := mk2_6_27_flux_contraction.
Local Notation Cval := mk2_6_27_flux_contractionE.

Local Lemma flux_dual_bound (v : H) (L : R) :
  0 <= L -> (forall s : H, `|Q v s| <= L * N s) -> N v <= L.
Proof.
move=> hL hv.
have hSquare : N v * N v <= L * N v.
  by rewrite -expr2 inner_norm_sqr; exact: le_trans (ler_norm _) (hv v).
case: (eqVneq (N v) 0)=> [->|hneq]; first exact hL.
have hpos : 0 < N v by rewrite lt_def hneq inner_norm_nonnegative.
by rewrite -(ler_pM2r hpos).
Qed.

Local Lemma contraction_norm A v M :
  0 <= M -> (opnorm A <= M%:E)%E -> N (C A v) <= M * N v.
Proof.
move=> hM hA; apply: flux_dual_bound; first exact: mulr_ge0 hM (inner_norm_nonnegative hH v).
move=> s; rewrite Cval.
exact: (@elliptic_form_value_bound R H N hN A M hA v s).
Qed.

Local Lemma contraction_difference A A' v v' :
  C A v - C A' v' = C A (v-v') + C (A-A') v'.
Proof.
apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (inner_left_separates hH)=> s.
rewrite ![Q (_ - _) s](bilBl (inner_bilinear hH))
  [Q (_+_) s](bilDl (inner_bilinear hH)) !Cval.
rewrite (bilBl (elliptic_form_symmetric_bilinear A).1).
change (A [tuple v; s] - A' [tuple v'; s] -
  (A [tuple v; s] - A [tuple v'; s] + (A [tuple v'; s] - A' [tuple v'; s])) = 0).
ring.
Qed.

(** The coefficient carries its operator norm and the gradient its
    Hilbert norm. The proof splits the difference of the contraction
    into the difference in each factor, as in 6.22 and 6.27(g). *)
Theorem mk2_6_27_flux_product_bound (K : set Xmet) (A : Xmet -> B) (v : Xmet -> Hmet)
    (t delta a0 a1 b : R) (x0 : Xmet) :
  K x0 -> 0 < t -> 0 <= a0 -> 0 <= a1 ->
  (forall x, K x -> (opnorm (A x) <= a0%:E)%E) ->
  (forall x y, K x -> K y ->
    (opnorm (A x - A y)%R <= (a1 * real_power (mdist x y) delta)%:E)%E) ->
  @ho_scaled_norm R Xmet Hmet N v K t delta = b%:E ->
  (@ho_scaled_norm R Xmet Hmet N (fun x => (C (A x) (v x) : Hmet)) K t delta <=
    ((a0 + real_power t delta * a1) * b)%:E)%E.
Proof.
move=> hx0 ht ha0 ha1 ha hA hv.
have [b0 [b1 [hb0 [_ [hb [hV hVH]]]]]] := ho_scaled_norm_parts hx0 ht hv.
have hb1 := hVH.1.
have hSize x : K x -> N (C (A x) (v x)) <= a0 * b0.
  move=> hx; exact: le_trans (@contraction_norm (A x) (v x) a0 ha0 (ha x hx)) (ler_wpM2l ha0 (hV x hx)).
have hHolder : is_holder_bound K (fun x => (C (A x) (v x) : Hmet))
    delta (a0*b1 + a1*b0).
  split; first exact: addr_ge0 (mulr_ge0 ha0 hb1) (mulr_ge0 ha1 hb0).
  move=> x y hx hy; rewrite inner_metric_distanceE contraction_difference.
  pose p := real_power (mdist x y) delta.
  have hp : 0 <= p := real_power_nonnegative _ _.
  have hFirst := @contraction_norm (A x) (v x-v y) a0 ha0 (ha x hx).
  have hSecond := @contraction_norm (A x-A y) (v y) (a1 * p) (mulr_ge0 ha1 hp) (hA x y hx hy).
  have hDiff := hVH.2 x y hx hy.
  rewrite inner_metric_distanceE in hDiff.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  apply: le_trans (lerD hFirst hSecond) _.
  have h := lerD (ler_wpM2l ha0 hDiff) (ler_wpM2l (mulr_ge0 ha1 hp) (hV y hy)).
  by rewrite !mulrA (mulrAC a1 p b0) -mulrDl in h.
apply: le_trans (ho_scaled_norm_bound t hSize (holder_constant_least_finite hHolder)) _.
rewrite lee_fin hb.
pose p := real_power t delta.
have hp : 0 <= p := real_power_nonnegative _ _.
have e : (a0+p*a1)*(b0+p*b1) - (a0*b0+p*(a0*b1+a1*b0)) =
    (p*a1)*(p*b1) by ring.
by rewrite -subr_ge0 e; exact: mulr_ge0 (mulr_ge0 hp ha1) (mulr_ge0 hp hb1).
Qed.
End FluxProducts.


Section LinearFluxSum.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation B := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (@scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (inner_norm_real_norm hS).
Local Notation N := (inner_norm hH).
Local Notation Xmet := (inner_metric_space hX).
Local Notation Hmet := (inner_metric_space hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation opnorm A :=
  (@symmetric_operator_norm R H R^o N GH.1 (fun t : R^o => `|t|) 2 A).

Variables (U : set X) (A : X -> B) (f : X -> Y) (Om : X -> H).
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x.
Variable s : seq 'I_m.
Local Notation I := (selection_index (size s)).
Local Notation left b := (@mk2_6_21_selected_word m s b).
Local Notation right b := (left (selection_flip (size s) b)).
Local Notation source := (regularity_partial hH U Om s).
Local Notation flux := (@mk2_6_20_flux R m k U A f Om s).
Local Notation grad b :=
  (@current_map_differential R m k U (regularity_partial hY U f (left b))).
Variable dA : seq 'I_m -> X -> B.
Local Notation term b x := (mk2_6_27_flux_contraction (dA (right b) x) (grad b x)).

Hypotheses
  (hf : norm_class GX GY U f (size s).+1)
  (hA : forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s))
  (hO : norm_class GX GH U Om (size s))
  (hDA : forall w x (tau sigma : H), (size w <= size s)%N -> U x ->
    elliptic_form_value (dA w x) tau sigma =
      regularity_partial hS U (fun z => (A z [tuple tau; sigma] : R^o)) w x).

(** The differentiated flux in the estimate of Lemma 6.27(g) is a
    finite sum of contractions with derivatives of the coefficient. *)
Lemma mk2_6_27_flux_contraction_sum x :
  U x -> flux x = source x - \sum_(b : I | right b != [::]) term b x.
Proof.
move=> hx; apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (inner_left_separates hH)=> sigma.
pose L := regularity_inner_functional hH sigma.
change (L (flux x - (source x - \sum_(b : I | right b != [::]) term b x)) = 0).
rewrite !linearB linear_sum.
change (L (flux x) + (- L (source x) -
  - (\sum_(b : I | right b != [::]) L (term b x))) = 0).
have e (a b : R^o) : -a - -b = -(a-b) by rewrite opprK opprB addrC.
rewrite e.
apply/eqP; rewrite subr_eq0; apply/eqP.
change (Q (flux x) sigma = Q (source x) sigma -
  \sum_(b : I | right b != [::]) Q (term b x) sigma).
rewrite (@mk2_6_21_flux_shuffle_selection R m k U A f Om hU s sigma x hf hA hO hx).
congr (_ - _); apply: eq_bigr=> b _.
rewrite mk2_6_27_flux_contractionE hDA //.
by rewrite mk2_6_21_selected_word_size; exact: selected_size.
Qed.
Variables (K : set Xmet) (t delta : R).
Local Notation scaled v := (@ho_scaled_norm R Xmet Hmet N v K t delta).
Local Notation neg v := (fun x : Xmet => (-v x : Hmet)).

Local Lemma scaled_neg (v : Xmet -> Hmet) : scaled (neg v) = scaled v.
Proof.
have hQ : holder_quotients K (neg v) delta = holder_quotients K v delta.
  apply: funext=> z; apply: propext.
  rewrite /holder_quotients.
  have e x y : mdist ((-v x : Hmet)) (-v y) = mdist (v x) (v y).
    rewrite !inner_metric_distanceE.
    have e' : - v x - - v y = -(v x - v y) by rewrite opprK opprB addrC.
    by rewrite e' inner_normN.
  split.
  - case=> [hz|[x [y [hx [hy [hxy hz]]]]]]; first by left.
    right; exists x, y; by rewrite -e.
  - case=> [hz|[x [y [hx [hy [hxy hz]]]]]]; first by left.
    right; exists x, y; by rewrite e.
have hHolder := holder_constant_specification K (neg v) delta.
rewrite hQ in hHolder.
rewrite /ho_scaled_norm (extended_supremum_unique hHolder (holder_constant_specification K v delta)).
congr (_ + _)%E; congr ereal_sup.
apply: funext=> z; apply: propext.
by split=> [[x hx <-]|[x hx <-]]; exists x=> //; rewrite inner_normN.
Qed.

Local Lemma scaled_sum_bound (J : Type) (r : seq J) (p : pred J)
    (F : J -> Xmet -> Hmet) (a : J -> R) :
  (forall j, p j -> (scaled (F j) <= (a j)%:E)%E) ->
  (scaled (fun x => ((\sum_(j <- r | p j) F j x)%R : Hmet)) <=
    (\sum_(j <- r | p j) a j)%R%:E)%E.
Proof.
move=> hF; elim: r=> [|j r ih].
  rewrite big_nil.
  have -> : (fun x : Xmet => (\sum_(i <- [::] | p i) F i x : Hmet)) =
      (fun _ : Xmet => (0 : Hmet)) by apply: funext=> x; rewrite big_nil.
  have hZero : is_holder_bound K (fun _ : Xmet => (0 : Hmet)) delta 0.
    by split=> // x y hx hy; rewrite mdistxx mul0r.
  have hValue (x : Xmet) : K x -> N (0 : Hmet) <= 0 by move=> _; rewrite inner_norm0.
  have h := ho_scaled_norm_bound t hValue (holder_constant_least_finite hZero).
  by rewrite mulr0 addr0 in h.
rewrite big_cons.
case hj : (p j).
  have -> : (fun x => (\sum_(i <- j::r | p i) F i x : Hmet)) =
      (fun x => (F j x + \sum_(i <- r | p i) F i x : Hmet)).
    by apply: funext=> x; rewrite big_cons hj.
  apply: le_trans (@ho_scaled_norm_add R Xmet H _ hH K (F j)
    (fun x => \sum_(i <- r | p i) F i x) t delta) _.
  rewrite EFinD; exact: leeD (hF j hj) ih.
have -> : (fun x => (\sum_(i <- j::r | p i) F i x : Hmet)) =
    (fun x => (\sum_(i <- r | p i) F i x : Hmet)).
  by apply: funext=> x; rewrite big_cons hj.
exact ih.
Qed.

(** The scaled norm of the differentiated flux is bounded by the
    load norm and the sum of the coefficient–gradient product bounds.
    Each selection assigns distinct positions to the two factors. *)
Theorem mk2_6_27_flux_scaled_sum (x0 : Xmet) (a0 a1 G : nat -> R) (O : R) :
  K x0 -> K `<=` U -> 0 < t ->
  (forall w : seq 'I_m, (size w <= size s)%N -> 0 <= a0 (size w) /\ 0 <= a1 (size w)) ->
  (forall w x, (size w <= size s)%N -> K x -> (opnorm (dA w x) <= (a0 (size w))%:E)%E) ->
  (forall w x y, (size w <= size s)%N -> K x -> K y ->
    (opnorm (dA w x - dA w y)%R <= (a1 (size w) * real_power (mdist x y) delta)%:E)%E) ->
  (forall b : I, right b != [::] -> (scaled (grad b) <= (G (size (left b)))%:E)%E) ->
  (scaled source <= O%:E)%E ->
  (scaled flux <=
    (O + \sum_(j < size s) ('C(size s,j))%:R *
      ((a0 (size s-j)%N + real_power t delta * a1 (size s-j)%N) * G j))%:E)%E.
Proof.
move=> hx0 hKU ht ha hAnorm hAholder hG hSrc.
rewrite -(@mk2_6_27_flux_shuffle_multiplicities R m s
  (fun i => a0 i + real_power t delta * a1 i) G).
pose negTerm (b : I) (x : Xmet) : Hmet := - term b x.
pose bound (b : I) := (a0 (size (right b)) + real_power t delta * a1 (size (right b))) * G (size (left b)).
have hCount b : right b != [::] -> (scaled (negTerm b) <= (bound b)%:E)%E.
  move=> hb; rewrite /negTerm scaled_neg.
  pose d := scaled (grad b).
  have hN0 : (0 <= (N (grad b x0))%:E)%E by rewrite lee_fin; exact: inner_norm_nonnegative.
  have hNonnegative : (0 <= d)%E :=
    le_trans hN0 (@ho_scaled_norm_ge_value R Xmet Hmet N (grad b) K t delta x0 hx0).
  have hFin : d \is a fin_num.
    by rewrite (ge0_fin_numE hNonnegative); exact: le_lt_trans (hG b hb) (ltry _).
  have hd : scaled (grad b) = (fine d)%:E := esym (fineK hFin).
  have hUpper : fine d <= G (size (left b)).
    by have h := hG b hb; rewrite hd lee_fin in h.
  have hOrder : (size (right b) <= size s)%N.
    by rewrite mk2_6_21_selected_word_size; exact: selected_size.
  have [ha0 ha1] := ha (right b) hOrder.
  apply: le_trans (@mk2_6_27_flux_product_bound R m k K (dA (right b)) (grad b)
    t delta _ _ (fine d) x0 hx0 ht ha0 ha1 (fun x => hAnorm (right b) x hOrder)
    (fun x y => hAholder (right b) x y hOrder) hd) _.
  rewrite lee_fin /bound.
  have hCoeff : 0 <= a0 (size (right b)) + real_power t delta * a1 (size (right b)).
    exact: addr_ge0 ha0 (mulr_ge0 (real_power_nonnegative t delta) ha1).
  exact (@ler_wpM2l R _ hCoeff _ _ hUpper).
pose rest (x : Xmet) : Hmet := \sum_(b : I | right b != [::]) negTerm b x.
have hRest : (scaled rest <= (\sum_(b : I | right b != [::]) bound b)%:E)%E.
  by rewrite /rest; apply: scaled_sum_bound=> b hb; exact: hCount.
have hEq x : K x -> flux x = source x + rest x.
  move=> hx; rewrite (@mk2_6_27_flux_contraction_sum x (hKU x hx)) /rest.
  by rewrite -sumrN.
rewrite (@ho_scaled_norm_agree R Xmet H _ hH N flux (fun x => source x + rest x) K t delta hEq).
apply: le_trans (@ho_scaled_norm_add R Xmet H _ hH K source rest t delta) _.
rewrite EFinD.
exact: leeD hSrc hRest.
Qed.
End LinearFluxSum.
