(** Federer (1969), 4.3.20, p. 463. The signed subtraction
    image of a compact product current is constant near zero
    if the support of its boundary misses the diagonal. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormRegularity
  EuclideanBlockCoordinates CurrentSpaces CurrentBoundary CurrentDegreeTransport CurrentDegreeTransportSupport
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentWholeSupportClosed
  CurrentSupportExtensionality CurrentProperSupport CurrentCompactMapProper
  CurrentPushforwardSealed CurrentPushforwardSupport CurrentPushforwardBoundary CurrentEuclideanLinearSmooth
  CurrentPushforwardNormality CurrentZeroPushforward CurrentFlatSmoothPushforward
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzCompactImage
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions RectifiableCurrentPushforward
  BoundaryRectifiabilityTopDegree
  MapSliceSmoothLimit EuclideanFundamentalCurrent CurrentAmbientCartesianProduct
  CurrentAmbientProductBoundaryAll CurrentIntersectionMaps CurrentKroneckerConstancy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerProductIndex.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation d := (n+n)%N.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation T j := (real_norm_metric_space (hN j)).
Local Notation Full j := (@setT (X j)).
Local Notation hFull j := (fun x : X j => fun _ : True => @norm_full_domain_interior R (X j) (N j) x).
Local Notation Range j := (fun (_ : X j) (_ : True) => (Logic.I : True)).
Local Notation C j k := (@current_space R h2 j (Full j) (hFull j) k).
Local Notation spt j k := (@current_support R h2 j (Full j) (hFull j) k).
Local Notation f := (@current_intersection_difference R n).
Local Notation hF := (@current_euclidean_linear_smooth R d n f (Full d) (hFull d)).
Local Notation hLip := (@map_slice_smooth_local_lipschitz R d n (Full d) f hF).
Local Notation Flat i k := (@is_flat_current R h2 i k (Full i) (hFull i)).
Local Notation Rect i k := (@is_rectifiable_current R h2 i (Full i) (hFull i) k).
Local Notation Proper k P := (@is_current_proper_on_support R h2 d n k
  (Full d) (hFull d) (Full n) P f (Range d)).
Local Notation image k P hp := (@CurrentPushforward.value R h2 d n k
  (Full d) (Full n) (hFull d) (hFull n) P f (Range d) hF hp).

(** Source for [current_kronecker_subtraction_proper]: the
    compact-support pushforward at the end of Federer 4.3.20,
    p. 463, by the properness criterion of 4.1.7, p. 359. *)
Lemma current_kronecker_subtraction_proper (P : C d n) :
  @compact (T d) (spt d n P) -> Proper n P.
Proof.
exact: (@current_compact_map_proper R h2 d n n (Full d) (Full n) (hFull d)
  P f (Range d) (norm_class_continuous (hF 0%N))).
Qed.

(** Source for [current_kronecker_subtraction_flat]: the flat
    image at the end of Federer 4.3.20, p. 463, by 4.1.14,
    pp. 370–371. The actual smooth pushforward agrees with
    the flat Lipschitz pushforward. *)
Lemma current_kronecker_subtraction_flat (P : C d n) (hp : Proper n P) :
  Flat d n P -> Flat n n (image n P hp).
Proof.
move=> hP.
rewrite -(@current_flat_lipschitz_pushforward_smooth R h2 d n n
  (Full d) (Full n) (hFull d) (hFull n) f (Range d) hLip P hP hF hp).
exact: (@CurrentFlatLipschitzPushforward.laws R h2 d n n
  (Full d) (Full n) (hFull d) (hFull n) f (Range d) hLip P hP).1.
Qed.

(** Source for [current_kronecker_subtraction_rectifiable]:
    the coefficient assertion of Federer 4.3.20, p. 463,
    uses the original image law for rectifiable currents
    in 4.1.24, p. 380. *)
Lemma current_kronecker_subtraction_rectifiable (P : C d n) (hp : Proper n P) :
  Rect d n P -> Rect n n (image n P hp).
Proof.
move=> hR.
pose hP := (rectifiable_current_is_flat_finite_mass hR).1.
have [K hK] := hR.
rewrite -(@current_flat_lipschitz_pushforward_smooth R h2 d n n
  (Full d) (Full n) (hFull d) (hFull n) f (Range d) hLip P hP hF hp).
eexists.
exact: (@rectifiable_current_lipschitz_pushforward R h2 d n n
  (Full d) (Full n) (hFull d) (hFull n) f (Range d) hLip K P hP hK).
Qed.

(** Source for [is_current_kronecker_product_index]: the
    local coefficient of the signed subtraction image in
    Federer 4.3.20, p. 463. The parameter l is the second
    degree in the complementary-dimensional product. *)
Definition is_current_kronecker_product_index l (P : C d n) (hp : Proper n P) (c : R) : Prop :=
  ~ spt n n ((-1:R)^+l *: image n P hp-c*: @euclidean_fundamental_current R h2 n) 0.
End CurrentKroneckerProductIndex.

Section CurrentKroneckerProductIndexPositive.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation d := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation C i k := (@current_space R h2 i (Full i) (hFull i) k).
Local Notation spt i k := (@current_support R h2 i (Full i) (hFull i) k).
Local Notation bd i := (@current_boundary R h2 i j (Full i) (hFull i)).
Local Notation f := (@current_intersection_difference R n).
Local Notation hf := (@current_euclidean_linear_smooth R d n f (Full d) (hFull d)).
Local Notation Proper k P := (@is_current_proper_on_support R h2 d n k
  (Full d) (hFull d) (Full n) P f Range).
Local Notation image k P hp := (@CurrentPushforward.value R h2 d n k
  (Full d) (Full n) (hFull d) (hFull n) P f Range hf hp).

(** Source for [current_kronecker_subtraction_boundary_avoids]:
    the boundary of the subtraction image has no support at
    zero, Federer 4.3.20, p. 463. Apply the proper-support
    and boundary pushforward laws of 4.1.7, p. 359. *)
Lemma current_kronecker_subtraction_boundary_avoids (P : C d n) (hp : Proper n P) :
  (forall x, f x = 0 -> ~ spt d j (bd d P) x) ->
  ~ spt n j (bd n (image n P hp)) 0.
Proof.
move=> hOff.
pose hpB := @current_pushforward_boundary_proper R h2 d n j (Full d) (Full n)
  (hFull d) P f Range hp.
rewrite (@current_pushforward_boundary R h2 d n j (Full d) (Full n)
  (hFull d) (hFull n) P f Range hf hp)=> h.
have [w hw eW] := @current_pushforward_support_image R h2 d n j (Full d) (Full n)
  (hFull d) (hFull n) (bd d P) f Range hf hpB 0 h.
exact: (hOff w eW hw).
Qed.

(** Source for [current_kronecker_product_index_positive]:
    existence and uniqueness of the coefficient at the end
    of Federer 4.3.20, p. 463, by top-degree constancy
    in 4.1.7, p. 357. *)
Theorem current_kronecker_product_index_positive l (P : C d n) (hp : Proper n P) :
  (forall x, f x = 0 -> ~ spt d j (bd d P) x) ->
  exists! c, @is_current_kronecker_product_index R h2 n l P hp c.
Proof.
move=> hOff.
pose Q := (-1:R)^+l *: image n P hp.
have hQ : ~ spt n j (bd n Q) 0.
  rewrite /Q linearZ=> h.
  have hU := @current_support_linear_union R h2 n j (Full n) (hFull n)
    ((-1:R)^+l) (bd n (image n P hp)) 0.
  rewrite addr0 in hU.
  case: (hU 0 h)=> hx.
  - exact: (@current_kronecker_subtraction_boundary_avoids P hp hOff hx).
  - exact: ((@current_empty_support_iff_zero R h2 n j (Full n) (hFull n) 0).2 erefl 0 hx).
exact: (@current_kronecker_local_coefficient R h2 n Q 0 hQ).
Qed.
End CurrentKroneckerProductIndexPositive.

Section CurrentKroneckerCartesian.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation d n := (n+n)%N.
Local Notation X n := (R_n R n).
Local Notation N n := (inner_norm (@euclidean_inner_productP R n)).
Local Notation M n := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full n := (@setT (X n)).
Local Notation hFull n := (fun x : X n => fun _ : True => @norm_full_domain_interior R (X n) (N n) x).
Local Notation Range n := (fun (_ : X (d n)) (_ : True) => (Logic.I : True)).
Local Notation C n k := (@current_space R h2 n (Full n) (hFull n) k).
Local Notation supp n k := (@current_support R h2 n (Full n) (hFull n) k).
Local Notation bd n k := (@current_boundary R h2 n k (Full n) (hFull n)).
Local Notation Flat n k := (@is_flat_current R h2 n k (Full n) (hFull n)).
Local Notation Avoid n k := (@current_ambient_boundary_avoids R h2 n k).
Local Notation f n := (@current_intersection_difference R n).
Local Notation g n := (@current_intersection_diagonal R n).
Local Notation hf n := (@current_euclidean_linear_smooth R (d n) n (f n) (Full (d n)) (hFull (d n))).
Local Notation Proper n k P := (@is_current_proper_on_support R h2 (d n) n k
  (Full (d n)) (hFull (d n)) (Full n) P (f n) (Range n)).
Local Notation img n k P hp := (@CurrentPushforward.value R h2 (d n) n k
  (Full (d n)) (Full n) (hFull (d n)) (hFull n) P (f n) (Range n) (hf n) hp).
Local Notation Product n k l S T := (@current_ambient_cartesian_product R h2 n n k l S T).
Local Notation Pair n k l e S T := (@current_degree_transport R h2 (d n) (Full (d n)) (hFull (d n))
  (k+l)%N n e (Product n k l S T)).
Local Notation Blk n := (@euclidean_block_split R n n).

(** Source for [current_kronecker_subtraction_local_index]:
    the positive degrees use the boundary hypothesis in
    Federer 4.3.20, p. 463. In ambient dimension zero, the
    convention for \(E^n\) of 4.1.7, p. 357, gives the
    point current of 4.1.10, p. 364. *)
Lemma current_kronecker_subtraction_local_index n l (P : C (d n) n) (hp : Proper n n P) :
  (forall x, f n x = 0 -> Avoid (d n) n P x) ->
  Avoid n n (img n n P hp) 0 /\
  exists! c, @is_current_kronecker_product_index R h2 n l P hp c.
Proof.
case: n P hp=> [|j] P hp hOff.
- split; first exact Logic.I.
  exact: (@current_kronecker_local_coefficient R h2 0%N
    ((-1:R)^+l *: img 0%N 0%N P hp) 0 Logic.I).
split.
- exact: (@current_kronecker_subtraction_boundary_avoids R h2 j P hp hOff).
exact: (@current_kronecker_product_index_positive R h2 j l P hp hOff).
Qed.

(** Source for [current_kronecker_cartesian_boundary_off_diagonal]:
    the two separation hypotheses on the original factors
    of Federer 4.3.20, p. 463, imply absence of the product
    boundary on the diagonal, by 4.1.8, p. 360. *)
Lemma current_kronecker_cartesian_boundary_off_diagonal n k l (e : (k+l = n)%N)
    (S : C n k) (T : C n l) :
  (forall x, supp n l T x -> Avoid n k S x) ->
  (forall x, supp n k S x -> Avoid n l T x) ->
  forall w, f n w = 0 -> Avoid (d n) n (Pair n k l e S T) w.
Proof.
move=> hS hT w hw.
have hDiag : [set g n x | x in setT] w by rewrite -current_intersection_kernel_diagonal.
have [x _ ex] := hDiag.
have eBlk : (Blk n w).1 = (Blk n w).2.
  by rewrite -ex current_intersection_diagonalE euclidean_block_joinK.
apply: ((@current_ambient_boundary_avoids_transport R h2 (d n) (k+l)%N n e
  (Product n k l S T) w).2).
apply: (@current_ambient_product_boundary_avoids R h2 n n k l S T w).
- move=> hy; apply: hS.
  by rewrite eBlk.
move=> hx; apply: hT.
by rewrite -eBlk.
Qed.

(** Source for [federer_4_3_20_kronecker_index]: the unique
    local coefficient of the signed subtraction image in
    Federer 4.3.20, p. 463. The sign (-1)^l is the printed
    (-1)^(n-k) since k+l=n. *)
Theorem federer_4_3_20_kronecker_index n k l (e : (k+l = n)%N)
    (S : C n k) (T : C n l) :
  Flat n k S -> Flat n l T -> Flat (d n) n (Pair n k l e S T) ->
  (forall x, supp n l T x -> Avoid n k S x) ->
  (forall x, supp n k S x -> Avoid n l T x) ->
  exists hp : Proper n n (Pair n k l e S T),
    Flat n n (img n n (Pair n k l e S T) hp) /\
    Avoid n n (img n n (Pair n k l e S T) hp) 0 /\
    exists! c, @is_current_kronecker_product_index R h2 n l (Pair n k l e S T) hp c.
Proof.
move=> [K hK] [L hL] hPair hS hT.
have hCS := @flat_supported_current_compact R h2 n k (Full n) (hFull n) K S hK.
have hCT := @flat_supported_current_compact R h2 n l (Full n) (hFull n) L T hL.
have hCP : @compact (M (d n)) (supp (d n) n (Pair n k l e S T)).
  rewrite current_degree_transport_support.
  exact: (@current_ambient_cartesian_product_compact R h2 n n k l S T hCS hCT).
pose hp := @current_kronecker_subtraction_proper R h2 n (Pair n k l e S T) hCP.
exists hp; split.
- exact: (@current_kronecker_subtraction_flat R h2 n (Pair n k l e S T) hp hPair).
apply: (@current_kronecker_subtraction_local_index n l (Pair n k l e S T) hp).
exact: (@current_kronecker_cartesian_boundary_off_diagonal n k l e S T hS hT).
Qed.

(** Source for [federer_4_3_20_kronecker_cycles]: positive-dimensional
    compact cycles have zero subtraction image and zero Kronecker
    index, Federer 4.3.20, p. 463, by the product boundary law of
    4.1.8, p. 360, and the top-degree cycle identity of 4.1.10, p. 364. *)
Theorem federer_4_3_20_kronecker_cycles j k l (e : (k+l = j.+1)%N)
    (S : C j.+1 k) (T : C j.+1 l) c
    (hp : Proper j.+1 j.+1 (Pair j.+1 k l e S T)) :
  @compact (M (d j.+1)) (supp (d j.+1) j.+1 (Pair j.+1 k l e S T)) ->
  (forall x, Avoid j.+1 k S x) -> (forall x, Avoid j.+1 l T x) ->
  @is_current_kronecker_product_index R h2 j.+1 l (Pair j.+1 k l e S T) hp c ->
  img j.+1 j.+1 (Pair j.+1 k l e S T) hp = 0 /\ c = 0.
Proof.
move=> hCompact hS hT hc.
pose P := Pair j.+1 k l e S T.
have hBound : bd (d j.+1) j P = 0.
  apply: (@current_empty_support_iff_zero R h2 (d j.+1) j
    (Full (d j.+1)) (hFull (d j.+1)) (bd (d j.+1) j P)).1=> w.
  change (Avoid (d j.+1) j.+1 P w).
  apply: ((@current_ambient_boundary_avoids_transport R h2 (d j.+1) (k+l)%N j.+1 e
    (Product j.+1 k l S T) w).2).
  exact: (@current_ambient_product_boundary_avoids R h2 j.+1 j.+1 k l S T w
    (fun _ => hS (Blk j.+1 w).1) (fun _ => hT (Blk j.+1 w).2)).
pose hpB := @current_pushforward_boundary_proper R h2 (d j.+1) j.+1 j
  (Full (d j.+1)) (Full j.+1) (hFull (d j.+1)) P (f j.+1) (Range j.+1) hp.
pose Q := img j.+1 j.+1 P hp.
have hBdQ : bd j.+1 j Q = 0.
  rewrite /Q (@current_pushforward_boundary R h2 (d j.+1) j.+1 j
    (Full (d j.+1)) (Full j.+1) (hFull (d j.+1)) (hFull j.+1) P
    (f j.+1) (Range j.+1) (hf j.+1) hp).
  exact: (@current_pushforward_of_zero R h2 (d j.+1) j.+1 j (Full (d j.+1)) (Full j.+1)
    (hFull (d j.+1)) (hFull j.+1) (f j.+1) (Range j.+1) (hf j.+1) (bd (d j.+1) j P) hpB hBound).
have hCQ := @current_pushforward_compact_support R h2 (d j.+1) j.+1
  (Full (d j.+1)) (Full j.+1) (hFull (d j.+1)) (hFull j.+1)
  (f j.+1) (Range j.+1) (hf j.+1) j.+1 P hp hCompact.
have eQ : Q = 0 := @top_degree_cycle_zero R h2 j Q hCQ hBdQ.
split; first exact eQ.
apply: (@current_kronecker_local_coefficient_unique R h2 j.+1 ((-1:R)^+l *: Q) 0 c 0 hc).
rewrite eQ scaler0 scale0r subrr.
exact: ((@current_empty_support_iff_zero R h2 j.+1 j.+1 (Full j.+1) (hFull j.+1) 0).2 erefl 0).
Qed.
End CurrentKroneckerCartesian.
