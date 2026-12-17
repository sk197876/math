(** Federer (1969), 4.1.8, p. 361, and 4.3.20, p. 460.
    The whole Euclidean block swap carries every Cartesian
    product to the signed reversed product. Its inverse
    is the block swap in the reverse direction. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassZeroTopology
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCartesianMap EuclideanCartesianSwap EuclideanCartesianSwapLinear
  ProperMapUP CurrentProperSupport CurrentInvertibleMapProperSupport CurrentPushforwardSealed CurrentSpaces
  CurrentCartesianDomain CurrentCartesianSwapDomain CurrentCartesianSwapPushforward
  CurrentCartesianProductSealed CurrentCartesianProductSwap CurrentAmbientCartesianProduct
  CurrentDomainTransport CurrentDegreeTransport CurrentDomainTransportDegree CurrentProperMapTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientProperProductSwap.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i k := (@current_space R h2 i (Full i) (hFull i) k).
Local Notation AB := (@euclidean_cartesian_set R m n (Full m) (Full n)).
Local Notation BA := (@euclidean_cartesian_set R n m (Full n) (Full m)).
Local Notation hAB := (@current_cartesian_domain_open R m n (Full m) (Full n) (hFull m) (hFull n)).
Local Notation hBA := (@current_cartesian_domain_open R n m (Full n) (Full m) (hFull n) (hFull m)).
Local Notation sw i j := (@euclidean_cartesian_swap_map R i j).
Local Notation f := (sw m n).
Local Notation g := (sw n m).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation hf i j := (@euclidean_cartesian_swap_smooth R i j (Full (i+j)%N) (hFull (i+j)%N)).
Local Notation OldRange := (fun w hw => @current_cartesian_swap_image R m n (Full m) (Full n) w hw).
Local Notation OldSmooth := (@euclidean_cartesian_swap_smooth R m n AB hAB).
Local Notation eAB := (@current_cartesian_full_domain R m n).
Local Notation eBA := (@current_cartesian_full_domain R n m).
Local Notation TrA k := (@current_domain_transport R h2 (m+n) AB hAB (Full (m+n)%N) eAB (hFull (m+n)%N) k).
Local Notation TrB k := (@current_domain_transport R h2 (n+m) BA hBA (Full (n+m)%N) eBA (hFull (n+m)%N) k).
Local Notation Proper k T := (@is_current_proper_on_support R h2 (m+n) (n+m) k
  (Full (m+n)%N) (hFull (m+n)%N) (Full (n+m)%N) T f (Range (m+n)%N)).

(** Source for [current_ambient_swap_whole_proper]: properness
    of the block swap in Federer 4.1.8, p. 361, on the whole domain. *)
Lemma current_ambient_swap_whole_proper : @is_proper_map (XT (m+n)%N) (XT (n+m)%N) f.
Proof.
move=> K hK.
have eK : f @^-1` K = g @` K.
  apply/seteqP; split=> x.
  - move=> hx; exists (f x); last exact: (@euclidean_cartesian_swapK R m n x).
    exact hx.
  - move=> [y hy <-]; change (K (f (g y))).
    have e : f (g y)=y := @euclidean_cartesian_swapK R n m y.
    by rewrite e.
rewrite eK.
have hg : continuous (g : XT (n+m)%N -> XT (m+n)%N).
  move=> x.
  exact: (@norm_class_zero_continuous_at R (X (n+m)%N) (X (m+n)%N)
    (N (n+m)%N) (N (m+n)%N) (hN (n+m)%N) (hN (m+n)%N)
    (Full (n+m)%N) g x (norm_class_continuous (hf n m 0%N)) Logic.I).
exact: continuous_compact (continuous_subspaceT hg) hK.
Qed.

(** Source for [current_ambient_swap_support_proper]: properness
    of the swap on an arbitrary current in Federer 4.1.8, p. 361. *)
Lemma current_ambient_swap_support_proper k (T : C (m+n)%N k) : Proper k T.
Proof.
apply: (@current_invertible_map_proper_on_support R h2 (m+n) (n+m) k
  (Full (m+n)%N) (Full (n+m)%N) (hFull (m+n)%N) T f g (Range (m+n)%N) (Range (n+m)%N)).
- by move=> x _; exact: euclidean_cartesian_swapK.
- by move=> x _; exact: euclidean_cartesian_swapK.
- exact: norm_class_continuous (hf n m 0%N).
Qed.

Local Notation Swap k T := (@CurrentPushforward.value R h2 (m+n) (n+m) k
  (Full (m+n)%N) (Full (n+m)%N) (hFull (m+n)%N) (hFull (n+m)%N)
  T f (Range (m+n)%N) (hf m n) (@current_ambient_swap_support_proper k T)).
Local Notation Deg k l e := (@current_degree_transport R h2 (n+m) (Full (n+m)%N) (hFull (n+m)%N) k l e).

(** Source for [current_ambient_proper_product_swap]: the signed
    Cartesian product swap of Federer 4.1.8, p. 361, on the whole
    Euclidean product and for arbitrary factor currents. *)
Theorem current_ambient_proper_product_swap k l (S : C m k) (T : C n l) :
  Deg _ _ (addnC k l) (Swap (k+l)%N (@current_ambient_cartesian_product R h2 m n k l S T)) =
  (-1:R)^+(k * l)%N *: @current_ambient_cartesian_product R h2 n m l k T S.
Proof.
pose P := @CartesianCurrentProduct.value R h2 m n k l (Full m) (Full n) (hFull m) (hFull n) S T.
have h := @current_cartesian_product_swap R h2 m n (Full m) (Full n) (hFull m) (hFull n) k l S T.
have hT := congr1 (TrB (l+k)%N) h.
rewrite current_domain_transport_degree (linZ (hom_linear (TrB (l+k)%N))) in hT.
have eImage := @current_proper_map_domain_transport R h2 (m+n) (n+m) AB BA hAB hBA
  f OldRange OldSmooth (Full (m+n)%N) (Full (n+m)%N) (hFull (m+n)%N) (hFull (n+m)%N)
  eAB eBA (Range (m+n)%N) (hf m n) (k+l)%N P
  (@current_cartesian_swap_proper_on_support R h2 m n (k+l)%N (Full m) (Full n) (hFull m) (hFull n) P)
  (@current_ambient_swap_support_proper (k+l)%N (TrA (k+l)%N P)).
change (TrB (k+l)%N (@current_cartesian_swap_current R h2 m n (Full m) (Full n)
  (hFull m) (hFull n) (k+l)%N P) = Swap (k+l)%N (TrA (k+l)%N P)) in eImage.
by rewrite eImage in hT.
Qed.
End CurrentAmbientProperProductSwap.
