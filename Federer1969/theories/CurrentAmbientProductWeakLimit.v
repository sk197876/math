(** Federer (1969), 4.1.8, p. 360, and 4.1.14, p. 370.
    The mixed-test equations identify a weak limit of
    Cartesian products when each factor has a weak limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  RealMetricBackground ScalarNormExtendedEmbedding NormSequenceLimitUnique
  CurrentSpaces CurrentEvaluation CurrentWeakSequenceLimit EuclideanCartesianMap
  CurrentCartesianDomain CurrentCartesianProductUP CurrentCartesianProductSealed
  CurrentCartesianProductUnique CurrentCartesianTestProductSealed CurrentDegreeTransport
  CurrentDomainTransport CurrentAmbientCartesianProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientProductWeakLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.

Local Lemma scalar_sequence_limit (a : nat -> R) b :
  (forall e : R, 0<e -> exists N : nat, forall i, (N<=i)%N -> `|a i-b|<e) <->
  (fun i => (a i : real_line_metric R)) @ \oo --> (b : real_line_metric R).
Proof.
split.
- move=> h; apply/cvg_ballP=> e he.
  have [N hN] := h e he.
  exists N=> // i hi.
  change (`|b-a i| < e).
  by rewrite distrC; exact: hN i hi.
move=> /cvg_ballP h e he.
have [N _ hN] := h e he.
exists N=> i hi.
have hBall : `|b-a i| < e := hN i hi.
by rewrite distrC in hBall.
Qed.

Variables m n k l : nat.
Local Notation d := (m+n)%N.
Local Notation X i := (R_n R i).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (inner_norm (@euclidean_inner_productP R i)) x).
Local Notation A := (@euclidean_cartesian_set R m n (U m) (U n)).
Local Notation hA := (@current_cartesian_domain_open R m n (U m) (U n) (hU m) (hU n)).
Local Notation C i p := (@current_space R h2 i (U i) (hU i) p).
Local Notation value i p := (@current_value R h2 i (U i) (hU i) p).
Local Notation Raw := (@CartesianCurrentProduct.value R h2 m n k l (U m) (U n) (hU m) (hU n)).
Local Notation Pure a b alpha beta :=
  (@CartesianTestProduct.value R h2 m n (U m) (U n) (hU m) (hU n) a b alpha beta).
Local Notation Weak i p := (@is_current_weak_sequence_limit R h2 i p (U i) (hU i)).

(** Source for [current_ambient_product_weak_identification]:
    the diagonal and off-diagonal test equations of Federer
    4.1.8, p. 360, persist under the weak limits of 4.1.14,
    p. 370, on both factors and on their actual product. *)
Theorem current_ambient_product_weak_identification (W : set (X d)) (eW : A=W)
    (hW : forall x, W x -> norm_domain_interior (inner_norm (@euclidean_inner_productP R d)) W x)
    (s : nat -> C m k) (t : nat -> C n l) (S : C m k) (T : C n l)
    (Q : @current_space R h2 d W hW (k+l)%N) :
  Weak m k s S -> Weak n l t T ->
  @is_current_weak_sequence_limit R h2 d (k+l)%N W hW
    (fun i => @current_domain_transport R h2 d A hA W eW hW (k+l)%N (Raw (s i) (t i))) Q ->
  Q = @current_domain_transport R h2 d A hA W eW hW (k+l)%N (Raw S T).
Proof.
move=> hs ht hQ.
subst W.
have eProof : hW = hA := Prop_irrelevance _ _.
subst hW.
have eSeq : (fun i => @current_domain_transport R h2 d A hA A (erefl _) hA (k+l)%N (Raw (s i) (t i))) =
    (fun i => Raw (s i) (t i)).
  by apply: funext=> i; rewrite current_domain_transport_refl.
rewrite eSeq in hQ.
rewrite current_domain_transport_refl.
apply: (@current_cartesian_product_unique R h2 m n k l (U m) (U n) (hU m) (hU n) S T).
  split.
  - move=> alpha beta.
    pose z := Pure k l alpha beta.
    pose q i := @current_value R h2 d A hA (k+l)%N (Raw (s i) (t i)) z.
    pose a i := value m k (s i) alpha.
    pose b i := value n l (t i) beta.
    have eq i : q i = a i * b i := (@CartesianCurrentProduct.laws R h2 m n k l
      (U m) (U n) (hU m) (hU n) (s i) (t i)).1 alpha beta.
    have hAB : (fun i => (q i : real_line_metric R)) @ \oo -->
        (value m k S alpha * value n l T beta : real_line_metric R).
      rewrite (funext eq).
      exact: (cvgM ((scalar_sequence_limit a _).1 (hs alpha)) ((scalar_sequence_limit b _).1 (ht beta))).
    exact: (@norm_sequence_limit_unique R R^o (fun v : R^o => `|v|)
      (@scalar_absolute_value_norm R) q _ _ (hQ z) ((scalar_sequence_limit q _).2 hAB)).
  move=> a b e hOff alpha beta.
  pose z := @current_test_degree_transport R h2 d A hA (a+b)%N (k+l)%N e (Pure a b alpha beta).
  pose q i := @current_value R h2 d A hA (k+l)%N (Raw (s i) (t i)) z.
  have eq i : q i = 0 := (@CartesianCurrentProduct.laws R h2 m n k l
    (U m) (U n) (hU m) (hU n) (s i) (t i)).2 a b e hOff alpha beta.
  apply: (@norm_sequence_limit_unique R R^o (fun v : R^o => `|v|) (@scalar_absolute_value_norm R)
    q _ _ (hQ z)).
  move=> r hr; exists 0%N=> i _; by rewrite (eq i) subrr normr0.
exact: (@CartesianCurrentProduct.laws R h2 m n k l (U m) (U n) (hU m) (hU n) S T).
Qed.
End CurrentAmbientProductWeakLimit.
