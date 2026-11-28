BEGIN{p=1}
{ n=gsub(/\f/,"&"); if (index($0, pat)>0) print "page", p, ":", substr($0,1,160); p+=n }
